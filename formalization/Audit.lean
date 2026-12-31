import V2
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check every declaration contributed by v2 and both imported proof libraries. -/
set_option maxRecDepth 9500
open Lean in
run_cmd do
  let env ← getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := (← IO.getEnv "V2_AUDIT_MODULES").getD ""
  let includeMod := (modules.splitOn " ").foldl (fun (m : NameSet) s => m.insert s.toName) {}
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for (nm, _) in env.constants do
    if let some idx := env.getModuleIdxFor? nm then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`BorderRank).isPrefixOf mod || (`OAI).isPrefixOf mod || includeMod.contains mod ||
          (`ThinMatmul).isPrefixOf mod || mod == `V2 || mod.toString.startsWith "Border" then
        seen := seen.insert mod
        count := count+1
        for ax in ← Lean.collectAxioms nm do
          unless permitted.contains ax do
            throwError "Unexpected axiom {ax} in {nm} from {mod}"
  unless seen.contains `BorderRank.Manuscript && seen.contains `BorderRank.Established &&
      seen.contains `OAI.LinearAlgebra.MatrixExponent.FieldFormula do
    throwError "Missing v2 proof modules"
  logInfo m!"Axiom audit passed for {count} declarations in {seen.size} modules."

#print axioms BorderRank.OAI.all_fields
#print axioms BorderRank.Tensor.concise
#print axioms BorderRank.Circuit.Computes.rank_bound
#print axioms BorderRank.Manuscript.asymptotic_rank
#print axioms BorderRank.Manuscript.square_limit
#print axioms BorderRank.Manuscript.separation
#print axioms BorderRank.Manuscript.multiplications
open BorderRank.Manuscript
#print axioms BorderRank.contacts
#print axioms BorderRank.available
#print axioms squares
#print axioms batches
#print axioms batch_bound
#print axioms compression
#print axioms conversion
#print axioms trade
#print axioms all_batches
#print axioms all_rectangles
#print axioms moment
#print axioms fixed
#print axioms typical
#print axioms line
#print axioms widths
#print axioms transition_formula
#print axioms transition_bound
#print axioms small_window
#print axioms gap_window
#print axioms large_window
#print axioms quadratic
#print axioms curves
#print axioms counts
#print axioms quarter
#print axioms threshold_lower
#print axioms threshold_tail
#print axioms threshold
#print axioms BorderRank.Manuscript.asymptotic_le_border
#print axioms BorderRank.Manuscript.border_limit
#print axioms BorderRank.Manuscript.widths_abs
#print axioms BorderRank.Manuscript.uniform_square_moment
#print axioms BorderRank.Manuscript.uniform_square_density
#print axioms BorderRank.Manuscript.interval_harmonic_mass
#print axioms BorderRank.Manuscript.interval_of_moment
#print axioms BorderRank.Manuscript.separation_indices
#print axioms BorderRank.Manuscript.separation_interval
#print axioms BorderRank.Manuscript.separation_interval_binary
#print axioms BorderRank.Manuscript.perCopy_one
#print axioms BorderRank.Manuscript.sharp_square_binary
#print axioms BorderRank.Manuscript.separation_binary
#print axioms BorderRank.Manuscript.square_rank_separation
#print axioms BorderRank.Manuscript.multiplications_binary
#print axioms BorderRank.Circuit.MultipliesPointwise.multiplies
#print axioms BorderRank.Manuscript.multiplications_pointwise
#print axioms BorderRank.Manuscript.no_uniform_circuit_bound
