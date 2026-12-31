# Arithmetic Tensor Geometry at Finite Size in Lean

[Paper](../main.pdf) · [Theorem statements](BorderRank/Manuscript.lean) · [Proof map](PROOF-MAP.md) · [Audit results](audit.txt)

[Theorem 1.1](V2.lean#L873) combines all three bounds on the
[rank separation](V2.lean#L805) `β_N = B(S_N)/N^ω`. The logarithms in
this statement are base two, as in the paper. The constants are chosen
before the field.

* [Upper bound and every-size lower bound](V2.lean#L829). For every
  sufficiently large `N`, `(log₂ N)^c ≤ β_N ≤ C √(log₂ N)` with `c > 1/11550`.
* [Sharpness in intervals](V2.lean#L782). For every real `n ≥ 16`, one
  `N = 2^j` in `[n, 2^((log₂ n)^2)]` satisfies
  `β^(r)(S_N) ≥ c₀ √(log₂ N / (1 + log₂ r))` for every positive integer `r`.
  The [one-product case](V2.lean#L814) takes `r = 1`.

For each positive integer `N`, [square_limit](BorderRank/SeparationRate.lean#L29)
and [border_limit](V2.lean#L614) identify `N^ω` as the common limit of the
roots of the ordinary ranks and geometric border ranks of the powers.

[Symbolic circuits](V2.lean#L862) require at least `N^ω (log₂ N)^c / 2`
multiplication gates at every sufficiently large size. Over an
[infinite field](V2.lean#L926), correctness on all inputs suffices.
[no_uniform_circuit_bound](V2.lean#L935) shows that for each fixed `D`
the number of multiplication gates exceeds `D N^ω` at all large sizes.

## Proof map

The [paper README](../README.md#proof-map) traces the three arguments
behind Theorem 1.1. The [theorem index](PROOF-MAP.md) links all eleven
theorems to their Lean statements. Import [V2](V2.lean) and open
`BorderRank.Manuscript` to use them.

| To follow the proof of | Start with | Then see |
| --- | --- | --- |
| The lower bound at every size | [Compression](BorderRank/Manuscript.lean#L82) and [conversion](BorderRank/Manuscript.lean#L94) | [All batch sizes](BorderRank/Manuscript.lean#L51) and [the circuit consequence](V2.lean#L862) |
| Sharpness in intervals | [Sharing scalar products](BorderRank/TripodPacking.lean#L50) and [comparing sizes](BorderRank/AvailableTensor.lean#L92) | [Harmonic averaging](V2.lean#L705) and [square intervals](V2.lean#L782) |
| Frequency estimates in Appendix C | [The same reciprocal bound](V2.lean#L637) | [Both 9/10 proportions](V2.lean#L659) and [exceptional sizes](BorderRank/Manuscript.lean#L27) |
| The upper bound | [Splitting polynomial blocks](BorderRank/SteeringRelease.lean#L92) and [controlling shape error](BorderRank/SteeringMartingaleShapeSuccess.lean#L99) | [One rectangular product](BorderRank/AvailableUnsorted.lean#L90) and [the square case](BorderRank/SeparationRate.lean#L44) |

The [appendix guide](PROOF-MAP.md#how-the-proof-follows-the-appendices)
explains the alternative argument in Appendix H and the form of
Lemma K.1 used to prove Theorem 4.5.

## Reproduce the checks

Use Bash 4 or newer, Python 3.10 or newer and elan. The project pins
Lean 4.35.0-rc2 and the corresponding mathlib revision. The [OpenAI proof dependency](vendor/openai-math/README.md)
is included as Lean source. The [thin matrix multiplication proofs](https://github.com/izulin/thinmatmul/tree/f0ff8b1c08585df3914ebe0dfd036a4f5131fe49/formalization)
come from a sibling checkout named `asymmetric-sector-thin-matmul`.

If the sibling checkout is absent, run these commands from this
`formalization/` directory to obtain the revision used for the audit.

```sh
git clone --no-checkout https://github.com/izulin/thinmatmul.git ../../asymmetric-sector-thin-matmul
git -C ../../asymmetric-sector-thin-matmul checkout --detach f0ff8b1c08585df3914ebe0dfd036a4f5131fe49
```

Run the verifier from the same directory.

```sh
./verify.sh
```

The script obtains any missing mathlib cache entries and runs
[verify.py](verify.py) under Lake. With a prepared mathlib environment,
`lake env python3 -B verify.py` runs the same replay directly.
Set `JOBS` to change the number of concurrent Lean processes (default six).
Set `LEAN_NUM_THREADS` to change the threads per process (default two).
`V2_OFFLINE=1` skips the mathlib cache download.

For an additional replay in an empty kernel environment, use
`./verify.sh --kernel`. For interactive use, keep the compiled files
in a new directory. For example, the following commands check the
project and re-elaborate the public theorem statements.

```sh
./verify.sh --keep .lake/checked
LEAN_PATH="$PWD/.lake/checked" lake env lean V2.lean
```

By default the verifier starts with an empty temporary directory. It follows the
imports of [Audit.lean](Audit.lean), compiles the thin and OpenAI modules
from source, and checks that [V2.lean](V2.lean) reaches every file under
`BorderRank/`. A failed Lean invocation stops the build. The audit
collects transitive axioms for each declaration in the three libraries
and accepts only `propext`, `Classical.choice` and `Quot.sound`.
It also prints the dependencies of each main theorem separately.

The [audit record](audit.txt) includes the current manuscript and Lean
entry-point hashes. The latest check recompiled all 13 edited Lean files,
using the previous build for unchanged dependencies. It audited 103,084
declarations in 2,570 modules and replayed `V2` and its imports in an empty
kernel environment. The record also preserves the earlier clean build.
Run `./verify.sh --kernel` to rebuild everything from source.

## Read the formal statements

[Tensor and degeneration](BorderRank/Geometry.lean) use finite coordinate
sets on three legs. `A ⊵ B` means that every polynomial equation vanishing
on the images of `A` under triples of linear maps also vanishes on `B`.
[br](BorderRank/Rank.lean) is the least diagonal size giving this
degeneration over the coefficient field. For a tensor over a base field
`K`, [borderRank](BorderRank/AvailableClosure.lean) first extends scalars
to the algebraic closure. [rank](BorderRank/Circuit.lean) uses exact
maps over `K` itself. The distinction matters over finite fields.

The geometry used in the proof is constructed in
[Established.lean](BorderRank/Established.lean). The declarations
`contacts` and `available` discharge the spectral hypotheses of the
intermediate estimates. The only external Lean imports beyond the two
proof libraries are Lean and mathlib with its dependencies.
