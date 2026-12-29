#!/usr/bin/env python3
"""Build v2 and the exact transitive closure of its thin-paper and arithmetic tensor geometry imports from source."""

import argparse
import concurrent.futures as futures
import heapq
import os
from pathlib import Path
import re
import subprocess
import tempfile
from collections import defaultdict

HERE = Path(__file__).resolve().parent
THIN = HERE.parents[1] / "asymmetric-sector-thin-matmul" / "formalization"
IMPORT = re.compile(r"^import\s+([\w.]+)", re.M)


def locate(name):
    if name.startswith("OAI."):
        return HERE / "vendor" / "openai-math"
    if name.startswith("BorderRank.") or name in {"V2", "Audit"}:
        return HERE
    if name.startswith("ThinMatmul."):
        return THIN / "lean"
    if (THIN / "lean-real" / (name + ".lean")).is_file():
        return THIN / "lean-real"
    return None


def compile_project(out, *, kernel=False):
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(out), env.get("LEAN_PATH")]))
    env.setdefault("LEAN_NUM_THREADS", "2")
    sources = {}
    parents = defaultdict(set)
    pending = {}
    priority = {}
    visiting = set()

    def request(name):
        base = locate(name)
        if base is None:
            return False
        if name in visiting:
            raise RuntimeError(f"Import cycle at {name}")
        if name in sources:
            return True
        visiting.add(name)
        path = Path(*name.split("."))
        src = base / path.with_suffix(".lean")
        obj = out / path.with_suffix(".olean")
        sources[name] = (base, src, obj)
        pending[name] = set()
        for dep in IMPORT.findall(src.read_text()):
            if request(dep):
                pending[name].add(dep)
                parents[dep].add(name)
        visiting.remove(name)
        return True

    def prioritize(name, depth):
        if priority.get(name, 0) < depth:
            priority[name] = depth
            for dep in pending[name]:
                prioritize(dep, depth + 1)

    def compile_one(name):
        base, src, obj = sources[name]
        obj.parent.mkdir(parents=True, exist_ok=True)
        flags = ["-DmaxHeartbeats=2400000"] if name.startswith("OAI.") else []
        cmd = ["lean", *flags, "-R", str(base), "-o", str(obj), str(src)]
        subprocess.run(cmd, cwd=base, env=env, check=True)

    request("Audit")
    expected = {"BorderRank." + f.stem for f in (HERE / "BorderRank").glob("*.lean")}
    if missing := expected.difference(sources):
        raise RuntimeError(f"Missing from V2.lean: {sorted(missing)}")
    prioritize("Audit", 1)
    env["V2_AUDIT_MODULES"] = " ".join(sorted(set(sources) - {"Audit"}))
    workers = int(env.get("JOBS", 6))
    if workers < 1:
        raise ValueError("JOBS must be positive")
    ready = [(-priority[n], n) for n, deps in pending.items() if not deps]
    heapq.heapify(ready)
    active = {}
    count = 0
    with futures.ThreadPoolExecutor(workers) as pool:
        while ready or active:
            while ready and len(active) < workers:
                _, name = heapq.heappop(ready)
                active[pool.submit(compile_one, name)] = name
            done, _ = futures.wait(active, return_when=futures.FIRST_COMPLETED)
            for job in done:
                job.result()
                name = active.pop(job)
                count += 1
                print(f"[{count}/{len(sources)}] {name}", flush=True)
                for child in parents[name]:
                    pending[child].remove(name)
                    if not pending[child]:
                        heapq.heappush(ready, (-priority[child], child))
    if count != len(sources):
        raise RuntimeError(f"Only built {count} of {len(sources)} modules")
    external = sum(m.startswith("OAI.") for m in sources)
    print(f"Clean build passed for {len(expected)} v2 modules, "
          f"{len(sources)-len(expected)-2-external} thin modules and {external} OpenAI modules.")
    if kernel:
        subprocess.run(["leanchecker", "--fresh", "-v", "V2"], cwd=HERE, env=env, check=True)
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", action="store_true",
                        help="also replay V2 and its imports in an empty kernel environment")
    parser.add_argument("--keep", type=Path, metavar="NEW_DIRECTORY",
                        help="keep the compiled objects for interactive use")
    args = parser.parse_args()
    target = args.keep.resolve() if args.keep is not None else None
    os.chdir(HERE)
    if target is not None:
        target.mkdir(parents=True, exist_ok=False)
        compile_project(target, kernel=args.kernel)
    else:
        with tempfile.TemporaryDirectory(prefix="border-rank-") as work:
            compile_project(Path(work), kernel=args.kernel)
