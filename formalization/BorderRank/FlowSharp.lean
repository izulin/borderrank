import BorderRank.FlowPotential
import BorderRank.HeatReserve
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Heat Heat.Scale
variable {s : Scale} {l : Calendar} {n m i j : ℕ} {r t x z h k a v : ℝ}

variable {T b : ℝ}
theorem sharp {X Y m' n' a' : ℝ} (f : Param s v m' n' a' r X Y)
    (q : s.O (-6398) v) (e : s.B z 14 (x*v)) :
    let j := (Jet.single m' n' a' r X Y).mul x
    s.B z 18 j.lin ∧ s.B z (-6370) j.quad := by
  have c : s.B v (-6384) (drr n' a' X Y) := by
    unfold drr;rw [pow_two,pow_two]
    exact (f.slope.right (f.slope.erase q)).sub
      (f.radial.left (f.rad.right (f.rad.erase q)))
  have u : s.B z 14 (|x| * v) := e.dom (by rw [abs_mul,abs_abs,abs_mul])
  exact ⟨((f.slope.scale x).grow u).up, ((c.scale x).grow u).up⟩

theorem wideFactor (T r : ℝ) : H T r = exp (r/T/2)*Heat.G T r := by
  unfold H Heat.G;rw [← mul_div_assoc,← exp_add];congr 2;ring

structure Hot (s : Scale) (b T r : ℝ)  : Prop extends Window s b T r where
  inv : s.O (-6399) T⁻¹
  top : coeff b*decay T*exp (r/T/2) ≤ s.p 12
namespace Hot
variable (u : Hot s b T r)
include u
theorem large : s.B (Heat.G T r) 12 (coeff b*(decay T*H T r)) := by
  have p := coeff_pos u.bp
  have a := dec_pos u.tp
  have d := H_pos u.tp r
  unfold B;rw [abs_of_pos (by positivity),wideFactor]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right u.top (G_pos u.tp r).le)

theorem smallBound : s.B (Heat.G T r) 2 (-coeff b*A*(decay T*Heat.G T r)) :=
  (((u.coefficient_small u.regular).neg.left (B.scalar A (by
    rw [abs_of_pos Apos];linarith [Amax]))).left
      (B.self (G_pos u.tp r).le)).eq (by ring)

theorem radial : s.B (Heat.G T r) 5
    (-coeff b*((b+r)*decay (b+r)*Heat.G T r/T)) := by
  have p : s.O 1 (coeff b*decay (b+r)) :=
    B.of_pos (mul_pos (coeff_pos u.bp) (dec_pos u.rp)).le
      ((coeff_high u.bp (le_add_of_nonneg_right u.pos)).trans (by rw [first];linarith [s.big]))
  have e : s.O 6400 (b+r) := (B.pwr s 6400).eq u.rad
  exact (((p.neg.left e).left u.inv).left (B.self (G_pos u.tp r).le)).up.eq (by ring)

theorem pay : s.B (Heat.G T r*T⁻¹) 14
    (-coeff b*((b+r)*decay (b+r)*Heat.G T r/T)*(T⁻¹+(b+r)⁻¹)) := by
  have p : s.O 1 (coeff b*decay (b+r)) :=
    B.of_pos (mul_pos (coeff_pos u.bp) (dec_pos u.rp)).le
      ((coeff_high u.bp (le_add_of_nonneg_right u.pos)).trans (by rw [first];linarith [s.big]))
  have e : s.O 6400 (b+r) := (B.pwr s 6400).eq u.rad
  have f := p.neg.left ((e.left u.inv).sum (B.scalar 1))
  have i := u.rp
  exact (f.left (B.self (mul_pos (G_pos u.tp r) (inv_pos.mpr u.tp)).le)).up.eq
    (by field_simp)

theorem weight : s.B (Heat.G T r*T⁻¹) 14 (W b T r) :=
  (((B.self (G_pos u.tp r).le).sum u.large).mul
    (B.self (inv_pos.mpr u.tp).le)).up.eq (by unfold W;ring)

end Hot
end BorderRank.Tripod.Capped.Rect.HeatFlow
