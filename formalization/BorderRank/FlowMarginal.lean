import BorderRank.FlowSelect

/-! The earliest deadline in a maximizing subset. Removing it can
decrease the logarithmic part by at most its relative mass. -/
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Finset Steering GoodPath Heat
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace Calendar
variable {l : Calendar} {n i : ℕ} {r a : ℝ}

def tax (l : Calendar) (n : ℕ) (r a : ℝ) :=
  (l.e n r + a*l.P n 0 n r)/l.M n r 0
def mass (l : Calendar) (n : ℕ) (r : ℝ) (i : ℕ) :=
  l.fee i * Heat.G (l.T n i) r

theorem mass_sum (l : Calendar) (n : ℕ) (r : ℝ) :
    l.M n r 0 = ∑ i ∈ l.I, l.mass n r i := by simp [M,mass]

theorem Psmall (h : l.active n) (hr : 0 ≤ r) {t : ℝ} (ht : 0 < t)
    (hT : ∀ i ∈ l.I, t ≤ l.T n i) : |l.P n 0 n r| ≤ l.M n r 0/t := by
  apply le_trans (Pbound h 0 hr le_rfl)
  rw [show Family.fac 0 = 1 by norm_num [Family.fac],one_mul,M,mass_sum,sum_div]
  apply sum_le_sum
  intro i hi
  rw [pow_one,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (l.pos i hi) (G_pos (h.tp hi) _).le) ht (hT i hi)

theorem mass_pos (h : l.active n) (nn : l.I.Nonempty) (hp : ∀ i ∈ l.I, 0 < l.fee i)
    (r : ℝ) : 0 < l.M n r 0 := by
  rw [mass_sum]
  exact sum_pos (fun i hi => mul_pos (hp i hi) (G_pos (h.tp hi) r)) nn

theorem tax_low (h : l.active n) (hr : 0 ≤ r) (m : 0 < l.M n r 0)
    {t : ℝ} (ht : 0 < t) (hT : ∀ i ∈ l.I, t ≤ l.T n i) (ha : |a| ≤ 10*r) :
    -1 - 10*(r/t) ≤ l.tax n r a := by
  have e : -(l.M n r 0)/10 ≤ l.e n r := by
    rw [mass_sum,← sum_neg_distrib,sum_div]
    refine sum_le_sum fun i hi => ?_
    have p := reserve l.base (h i hi) hr
    have u := mul_pos (mul_pos (coeff_pos (zero_lt_one.trans_le l.base))
      (dec_pos (h.tp hi))) (H_pos (h.tp hi) r)
    rw [mass,← mul_neg,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (l.pos _ hi)
  have z := mul_le_mul ha (Psmall h hr ht hT) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at z
  rw [tax,le_div_iff₀ m]
  rw [show 10*r*(l.M n r 0/t) = 10*(r/t)*l.M n r 0 by ring] at z
  linarith only [e,(abs_le.mp z).1,m]

theorem marginal (h : l.active n) (hr : 0 ≤ r) (ha : |a| ≤ 10*r)
    (hp : ∀ j ∈ l.I, 0 < l.fee j) (hi : i ∈ l.I)
    (early : ∀ j ∈ l.I, l.due i ≤ l.due j)
    (win : (l.I.erase i).Nonempty → (l.remove i).value n r a ≤ l.value n r a) :
    coeff l.b*decay (l.T n i)*exp (r/l.T n i/2) ≤
      4+2*l.tax n r a + 40*(r/l.T n i) := by
  let t := l.T n i
  let y := l.mass n r i
  let e := l.e n r+a*l.P n 0 n r
  let e' := (l.remove i).e n r+a*(l.remove i).P n 0 n r
  let m := l.M n r 0
  let m' := (l.remove i).M n r 0
  let q := l.tax n r a
  have py : 0 < y := mul_pos (hp i hi) (G_pos (h.tp hi) _)
  have pt : 0 < t := h.tp hi
  have pm : 0 < m := mass_pos h ⟨i,hi⟩ hp _
  have em : m'+y=m := by simpa [mass,y,m,m'] using l.rm hi 0 n r
  have eq : e=q*m := (div_mul_cancel₀ _ pm.ne').symm
  have a₁ : e-e' ≤ (1+q)*y := by
    by_cases nn : (l.I.erase i).Nonempty
    · have p' : 0 < m' := mass_pos (l:=(l.remove i))
        (fun _ hj => h _ (mem_of_mem_erase hj)) nn (fun _ hj => hp _ (mem_of_mem_erase hj)) _
      have w : log m'/2 - e'/m' ≤ log m/2 - q := win nn
      have le : (log m-log m')*m' ≤ y := by
        rw [← log_div pm.ne' p'.ne']
        have a₁ := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos pm p')) p'.le
        rw [sub_mul,div_mul_cancel₀ _ p'.ne'] at a₁
        linarith only [a₁,em]
      have z := mul_le_mul_of_nonneg_right w p'.le
      rw [sub_mul,div_mul_cancel₀ _ p'.ne'] at z
      linarith only [z,le,eq,congrArg (q*·) em,py]
    · have p : (l.remove i).I = ∅ := not_nonempty_iff_eq_empty.mp nn
      have ep : (l.remove i).P n 0 n r = 0 := by
        have w := Pbound (l:=(l.remove i)) (n:=n) (t:=n)
          (fun _ hj => h _ (mem_of_mem_erase hj)) 0 hr le_rfl
        simpa [M,p] using w
      have e₀ : e' = 0 := by simp [e',Calendar.e,ep,p]
      have m₀ : m' = 0 := by simp [m',M,p]
      rw [m₀,zero_add] at em
      rw [eq,← em,e₀]
      linarith only [py]
  have a₂ : l.fee i * (coeff l.b * E l.b t r) ≤ e-e'+20*(r/t)*y := by
    have u := mul_le_mul ha (l.drop hi early le_rfl h hr) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at u
    have v : (l.remove i).e n r + l.fee i * (coeff l.b * E l.b t r) = l.e n r :=
      sum_erase_add _ _ hi
    unfold t y e e' mass
    unfold t at v
    rw [show 10*r*(2*l.fee i*Heat.G (l.T n i) r/l.T n i) =
      20*(r/l.T n i)*(l.fee i*Heat.G (l.T n i) r) by ring] at u
    linarith only [(abs_le.mp u).1,v]
  have a₃ := mul_le_mul_of_nonneg_left (reserve l.base (h i hi) hr) (hp _ hi).le
  rw [wide_ratio (h.tp hi)] at a₃
  apply le_of_mul_le_mul_right _ py
  change _ ≤ (4+2*q+40*(r/t))*y
  simp only [y,mass,t] at a₁ a₂ py ⊢
  linarith only [a₁,a₂,a₃,py]

end Calendar
end BorderRank.Tripod.Capped.Rect.HeatFlow
