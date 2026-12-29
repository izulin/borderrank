#!/usr/bin/env bash
# Replay the thin-paper and OpenAI dependencies, v2 and its axiom checks.
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" == --help || "${1:-}" == -h ]]; then
    exec python3 -B verify.py --help
fi
if ! command -v lake >/dev/null; then
    for home in ../../asymmetric-sector-thin-matmul/formalization/lean/.elan \
                ../../../proofs/asymmetric-sector-thin-matmul/lean/.elan; do
        if [[ -x "$home/bin/lake" ]]; then
            export ELAN_HOME="$(cd "$home" && pwd)"
            export PATH="$ELAN_HOME/bin:$PATH"
            break
        fi
    done
fi
if ! command -v lake >/dev/null; then
    echo 'Install elan and put lake on PATH to run this check.' >&2
    exit 1
fi
if [[ ! -f ../../asymmetric-sector-thin-matmul/formalization/lean-real/BorderSquare.lean ]]; then
    echo 'Expected the thin-paper checkout under papers/asymmetric-sector-thin-matmul.' >&2
    exit 1
fi
if [[ "${V2_OFFLINE:-0}" != 1 ]]; then
    mapfile -t vendor < <(find vendor/openai-math/OAI -name '*.lean')
    mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' \
        BorderRank/*.lean ../../asymmetric-sector-thin-matmul/formalization/lean-real/*.lean \
        "${vendor[@]}" | sort -u)
    for imp in "${imports[@]}"; do
        if [[ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/${imp//.//}.olean" ]]; then
            lake exe cache get "${imports[@]}"
            break
        fi
    done
fi
exec lake env python3 -B verify.py "$@"
