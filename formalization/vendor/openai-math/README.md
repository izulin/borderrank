# Arithmetic tensor geometry sources

These 511 Lean modules are the transitive imports needed from
[OpenAI/math at 0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra).
They retain the upstream directory layout under `lean/` and are distributed
under the [Apache License 2.0](LICENSE). The full revision is
`0364b3e06d1c3b91010358658966a9ae79491f15`.

The v2 library and the thin paper use Lean 4.35.0-rc2. Two upstream
proofs have small edits for this version of Lean.

* In [Lookup/Scan.lean](OAI/LinearAlgebra/MatrixExponent/Lookup/Scan.lean)
  the `convert` step closes the equality. We removed the two tactics that
  used to discharge the remaining goal.
* In [Routing/Control/Keys.lean](OAI/LinearAlgebra/MatrixExponent/Routing/Control/Keys.lean)
  the two endpoints of `ULift.ext` are now implicit.

Both files carry modification notices. The theorem statements are unchanged.
The v2 proof uses the same heartbeat allowance for each upstream module
and includes the modules in the recursive axiom audit.

The local [existence argument](../../BorderRank/OAIExistence.lean) and
[specialization argument](../../BorderRank/OAISpecialize.lean) identify
the additional proofs they adapt from this source.
