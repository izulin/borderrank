import BorderRank.HeatJet
noncomputable section
namespace BorderRank.Tripod.Capped.Heat
open Real Finset Steering GoodPath
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
open Scale
variable {s : Scale} {T R L c w r : ℝ}
def profile (m n a T R r : ℝ) := R^n * exp (-a*r/T) / T^m

theorem ratio_change {m n a Y : ℝ} (ht : 0 < T) (he : 0 < T-w) (hr : 0 < R)
    (hu : 0 < R+(L+c)) (hy : Y=R⁻¹ ∨ (Y=0 ∧ n=0)) :
    profile m n a (T-w) (R+(L+c)) (r+(L+c)) =
    profile m n a T R r * exp (stepLog m n a r T⁻¹ Y L c w) := by
  have re : n*log (1+(L+c)*Y) = n*(log (R+(L+c))-log R) := by
    rcases hy with rfl|⟨_,rfl⟩
    · rw [← log_div hu.ne' hr.ne',show 1+(L+c)*R⁻¹ = (R+(L+c))/R by field_simp]
    simp
  have te : log (1+ -(w*T⁻¹)) = log (T-w)-log T := by
    rw [← log_div he.ne' ht.ne',show 1+ -(w*T⁻¹) = (T-w)/T by field_simp;ring]
  have u : a*((L+c)+r*T⁻¹*w)*T⁻¹/(1+ -(w*T⁻¹)) =
      a*(r+(L+c))/(T-w)-a*r/T := by
    rw [show 1+ -(w*T⁻¹) = (T-w)/T by field_simp;ring]
    field_simp
    ring
  apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; unfold profile; positivity) (by rw [Set.mem_Ioi]; unfold profile; positivity)
  rw [log_mul (by unfold profile;positivity) (exp_pos _).ne', log_exp,stepLog,re,te,u]
  unfold profile
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_exp,log_rpow hu,log_rpow hr,log_rpow he,log_rpow ht]
  ring

theorem profileG (T R r : ℝ) : profile 1 0 1 T R r = G T r := by simp [profile,G]
theorem profileH (ht : 0 < T) (R r : ℝ) :
    profile (1+δ) 0 (1/2) T R r = decay T*H T r := by
  unfold profile decay H
  rw [rpow_zero,one_mul,rpow_add ht,rpow_one,rpow_neg ht.le,
    show -(1/2:ℝ)*r/T = -r/T/2 by ring]
  ring

theorem profileD (ht : 0 < T) (R r : ℝ) :
    profile (1+δ) 0 1 T R r = decay T*G T r := by
  unfold profile decay G
  rw [rpow_zero,one_mul,rpow_add ht,rpow_one,rpow_neg ht.le,neg_one_mul]
  ring

theorem profileP (hr : 0 < R) (T r : ℝ) :
    profile 2 a 1 T R r = R*decay R*G T r/T := by
  unfold profile decay G a
  rw [sub_eq_add_neg,rpow_add hr,rpow_one,neg_one_mul,rpow_two]
  ring

def gJet (T r : ℝ) := (Jet.single 1 0 1 r T⁻¹ 0).mul (G T r)
def hJet (T r : ℝ) := (Jet.single (1+δ) 0 (1/2) r T⁻¹ 0).mul (decay T*H T r)
def dJet (T r : ℝ) := (Jet.single (1+δ) 0 1 r T⁻¹ 0).mul (decay T*G T r)
def pJet (R T r : ℝ) := (Jet.single 2 a 1 r T⁻¹ R⁻¹).mul (R*decay R*G T r/T)
def eJet (B T r : ℝ) :=
  ((hJet T r).plus ((dJet T r).mul (-A))).plus ((pJet (B+r) T r).mul (-1))

@[simp] theorem gval (T r : ℝ) : (gJet T r).val = G T r := by simp [gJet,Jet.mul,Jet.single]
@[simp] theorem glin (T r : ℝ) : (gJet T r).lin = -(G T r/T) := by
  simp [gJet,Jet.mul,Jet.single,dr,div_eq_mul_inv]
@[simp] theorem ggen (T r : ℝ) : (gJet T r).gen r = 0 := by
  simp [gJet,Jet.gen,Jet.mul,Jet.single,drr,dr,dt]
  ring
@[simp] theorem eval (B T r : ℝ) : (eJet B T r).val = E B T r := by
  simp [eJet,hJet,dJet,pJet,Jet.mul,Jet.plus,Jet.single,E]
  ring
theorem egen {B : ℝ} (ht : 0 < T) (hr : 0 < B+r) :
    (eJet B T r).gen r = generator B T r := by
  simp only [eJet,hJet,dJet,pJet,Jet.plus,Jet.mul,Jet.single,Jet.gen,drr,dr,dt,
    generator,coefficient]
  field_simp
  ring
end BorderRank.Tripod.Capped.Heat
