import BorderRank.SteeringMartingaleShape

/-! # Compensation and balanced halving lists for a general shape -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath.Shape
open Clock Finset Real

variable (g : Direction)

def Interior (v : Triple) : Prop :=
  (∑ i, v i) = 1 ∧ ∀ i, 2*g.c ≤ v i

theorem base_interior : Interior g g.z := ⟨g.total,fun i => by linarith [g.pos,g.lower i]⟩

theorem Interior.lo {g : Direction} {v : Triple} (h : Interior g v) (i : Fin 3) : g.c ≤ v i :=
  by linarith [g.pos,h.2 i]

theorem norm_simplex {g : Direction} {v : Triple} (ht : ∑ i, v i = 1)
    (h : ∀ i, g.c ≤ v i) : ‖v‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [norm_eq_abs,abs_of_pos (g.pos.trans_le (h i))]
  exact (single_le_sum (f := v) (fun j _ => g.pos.le.trans (h j)) (mem_univ i)).trans ht.le

variable {g : Direction}
theorem compensation {z v : Triple} {T H : ℝ} (hz : Interior g z)
    (hv : Interior g v) (hd : ‖z-v‖ ≤ g.c)
    (ht : 0 ≤ T) (ht' : T ≤ H) (hh : 0 < H) :
    ∃ w : Triple, ‖w‖ ≤ 1 ∧ (∀ i, g.c ≤ w i) ∧ ‖w-v‖ ≤ 2*‖z-v‖ ∧
    ∀ i, (2*H-T)*z i = H*w i + (H-T)*v i := by
  let α := (H-T)/H
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht') hh.le
  have hα' : α ≤ 1 := (div_le_one hh).mpr (by linarith)
  let w := z + α • (z-v)
  have hsum : ∑ i, w i = 1 := by
    simp only [w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      sum_add_distrib,← mul_sum,sum_sub_distrib,hz.1,hv.1]
    ring
  have h₁ : ‖α • (z-v)‖ ≤ ‖z-v‖ := by
    rw [norm_smul,Real.norm_of_nonneg hα]
    exact mul_le_of_le_one_left (norm_nonneg _) hα'
  have h₂ (i : Fin 3) : g.c ≤ w i := by
    have h' := (coord_le (α • (z-v)) i).trans (h₁.trans hd)
    change g.c ≤ z i + (α • (z-v)) i
    linarith [abs_le.mp h',hz.2 i]
  refine ⟨w,norm_simplex hsum h₂,h₂,?_,?_⟩
  · unfold w
    rw [add_sub_right_comm,two_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl h₁)
  · intro i
    simp only [w,α,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

variable {f p p' n H T : ℕ} {z v : Triple} {a b : Sizes}
theorem cut (hn : 112 ≤ (n:ℝ)*g.c) (hp : 0 < p) (hH : n*p=H) (ht : 2*T ≤ H)
    (hdiv : f ∣ p) (hr : p ≤ 4*p') (hz : Interior g z) (hv : Interior g v)
    (hd : ‖z-v‖ ≤ g.c) (hf : Fits f p (2*H) T z a b) :
    ∃ (l : Targets.Plan) (w : Triple) (a' : Sizes), l.length = n ∧ (∀ i, a i = a' i + l.count i*p) ∧
      Targets.Discrepancy l w 14 ∧ ‖w‖ ≤ 1 ∧ (∀ i, g.c ≤ w i) ∧ ‖w-v‖ ≤ 2*‖z-v‖ ∧
      Fits f p' H T v a' b := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hn' : 1 ≤ n := Nat.pos_of_ne_zero (by intro he;rw [he] at hn;norm_num at hn)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hH' : (n:ℝ)*p=H := by exact_mod_cast hH
  have ht' : (2:ℝ)*T ≤ H := by exact_mod_cast ht
  have hpos : (0:ℝ) < H := by rw [← hH']; positivity
  obtain ⟨w,hw,hlo,hd',he⟩ := compensation hz hv hd (Nat.cast_nonneg T) (by linarith) hpos
  let y : Triple := fun i => ((a i:ℝ)-b i-((H:ℝ)-T)*v i)/p
  have h₁ (i : Fin 3) : |y i-n*w i| ≤ 8 := by
    have h := hf.near i
    push_cast at h
    unfold y
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hp']
      linarith only [abs_le.mp h,he i,congrArg (fun t => t*w i) hH']
    · rw [sub_le_iff_le_add,div_le_iff₀ hp']
      linarith only [abs_le.mp h,he i,congrArg (fun t => t*w i) hH']
  have h₂ (i : Fin 3) : 0 ≤ y i := by
    linarith [abs_le.mp (h₁ i),hn,mul_le_mul_of_nonneg_left (hlo i) (Nat.cast_nonneg (α := ℝ) n)]
  have hsum : ∑ i, y i = n := by
    unfold y
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum,
      hv.1,hf.left.sum_cast,hf.right.sum_cast,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith
  obtain ⟨m,hm,h₃⟩ := Targets.round h₂ hsum
  have h₄ (i : Fin 3) : |(m i:ℝ)-n*w i| ≤ 12 :=
    (abs_sub_le _ _ _).trans ((add_le_add (h₃ i) (h₁ i)).trans (by norm_num))
  obtain ⟨l,hl,hc,hdisc⟩ := Targets.exact_plan (by omega) hm h₄
  have herr (i : Fin 3) : |(a i:ℝ) - (m i:ℝ)*p - b i - ((H:ℝ)-T)*v i| ≤ 2*p := by
    have he' : (a i:ℝ) - (m i:ℝ)*p - b i - ((H:ℝ)-T)*v i = (y i-m i)*p := by
      unfold y
      field_simp
      ring
    rw [he',abs_mul,abs_of_pos hp',abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (h₃ i) hp'.le
  have hge (i : Fin 3) : b i+m i*p ≤ a i := by
    have hu : 112*(p:ℝ) ≤ H*g.c := by
      rw [← hH']
      linarith only [mul_le_mul_of_nonneg_right hn hp'.le]
    have hu' : 2*p ≤ ((H:ℝ)-T)*v i := by
      linarith only [hu,mul_le_mul_of_nonneg_right ht' g.pos.le,mul_le_mul_of_nonneg_left (hv.2 i)
        (show 0 ≤ (H:ℝ)-T by linarith),hp']
    have : (b i:ℝ)+(m i:ℝ)*p ≤ a i := by linarith [abs_le.mp (herr i)]
    exact_mod_cast this
  let a' : Sizes := fun i => a i-m i*p
  have hdiff (i : Fin 3) : a i = a' i + m i*p := by unfold a';have := hge i;omega
  have hb (i : Fin 3) : b i ≤ a' i := by unfold a';have := hge i;omega
  refine ⟨l,w,a',hl,fun i => by rw [hc];exact hdiff i,by norm_num at hdisc; exact hdisc,
    hw,hlo,hd',⟨⟨fun i => (hf.right.1 i).trans_le (hb i),?_⟩,hf.right,?_,?_⟩⟩
  · have h := hf.left.2
    simp only [hdiff,sum_add_distrib,← sum_mul,hm,hH] at h
    omega
  · intro i
    obtain ⟨k,hk⟩ := hf.div i
    obtain ⟨p'',hh⟩ := hdiv
    refine ⟨k-m i*p'',?_⟩
    have h : m i*p = f*(m i*p'') := by rw [hh];ring
    rw [Nat.mul_sub]
    have := hdiff i
    have := hb i
    omega
  · intro i
    have h := herr i
    rw [hdiff] at h
    push_cast at h
    simp only [add_sub_cancel_right] at h
    exact h.trans (by linarith [show (p:ℝ) ≤ 4*p' by exact_mod_cast hr])


end BorderRank.Steering.GoodPath.Shape
