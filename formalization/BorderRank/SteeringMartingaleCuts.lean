import BorderRank.SteeringMartingaleMesh
import BorderRank.SteeringTotals

/-! # Cutting a phase into its prescribed counts -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath
open Clock Finset Targets
set_option maxHeartbeats 650000

/-- Size M counts the three assigned lengths less one. -/
def Profile (M : ℕ) (a : Sizes) := (∀ i, 0 < a i) ∧ (∑ i, a i) = M+1

theorem Profile.size_eq {m : ℕ} {a : Sizes} (h : Profile m a) : size a = m := by
  rw [size,← Fin.sum_univ_three,h.2]
  omega

theorem Profile.sum_cast {m : ℕ} {a : Sizes} (h : Profile m a) :
    (∑ i, (a i:ℝ)) = (m:ℝ)+1 := by exact_mod_cast h.2

def Interior (z : Triple) : Prop := (∑ i, z i) = 1 ∧ ∀ i, 1/4 ≤ z i

theorem Interior.lo {z : Triple} (h : Interior z) (i : Fin 3) : 1/6 ≤ z i :=
  le_trans (by norm_num) (h.2 i)

theorem norm_simplex {z : Triple} (ht : ∑ i, z i = 1)
    (h : ∀ i, 1/6 ≤ z i) : ‖z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hn (j : Fin 3) : 0 ≤ z j := le_trans (by norm_num) (h j)
  rw [Real.norm_eq_abs,abs_of_nonneg (hn i)]
  exact (single_le_sum (f := z) (fun j _ => hn j) (mem_univ i)).trans ht.le

/-- The first halving compensates for all later biased ones. -/
theorem compensation {z v : Triple} {T H : ℝ} (hz : Interior z)
    (hv : Interior v) (hd : ‖z-v‖ ≤ 1/12)
    (ht : 0 ≤ T) (ht' : T ≤ H) (hh : 0 < H) :
    ∃ w : Triple, ‖w‖ ≤ 1 ∧ (∀ i, 1/6 ≤ w i) ∧ ‖w-v‖ ≤ 2*‖z-v‖ ∧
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
  have h₂ (i : Fin 3) : 1/6 ≤ w i := by
    have h' := (coord_le (α • (z-v)) i).trans (h₁.trans hd)
    change 1/6 ≤ z i + (α • (z-v)) i
    linarith [abs_le.mp h',hz.2 i]
  refine ⟨w,norm_simplex hsum h₂,h₂,?_,?_⟩
  · unfold w
    rw [add_sub_right_comm,two_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl h₁)
  · intro i
    simp only [w,α,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

/-- A cut is accurate to eight units of the current mesh and congruent
to the final profile on the last mesh. -/
structure Fits (f p H T : ℕ) (z : Triple) (a b : Sizes) : Prop where
  left : Profile H a
  right : Profile T b
  div : ∀ i, ∃ y, a i = b i + f*y
  near : ∀ i, |(a i:ℝ) - b i - ((H:ℝ)-T)*z i| ≤ 8*p

variable {f p p' n H T : ℕ} {z v : Triple} {a b : Sizes}

theorem last (hn : 1 ≤ n) (hp : 0 < p) (hH : n*p=H)
    (hf : Fits p p (2*H) H z a b) :
    ∃ l : Plan, l.length = n ∧ (∀ i, a i = b i+l.count i*p) ∧ Discrepancy l z 14 := by
  choose c hc using hf.div
  have hsum : ∑ i, c i = n := by
    have h := hf.left.2
    simp only [hc,sum_add_distrib,← mul_sum,hf.right.2] at h
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [mul_comm p n,hH]
    omega
  have h₁ (i : Fin 3) : |(c i:ℝ)-n*z i| ≤ 12 := by
    have h := hf.near i
    rw [hc,← hH] at h
    push_cast at h
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<p by exact_mod_cast hp)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p) ,← abs_mul,abs_le]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
    constructor <;> linarith [abs_le.mp h,Nat.cast_nonneg (α := ℝ) p]
  obtain ⟨l,hl,hc',hd⟩ := exact_plan hn hsum h₁
  refine ⟨l,hl,fun i => ?_,by norm_num at hd; exact hd⟩
  rw [hc',hc,mul_comm]

theorem cut (hn : 672 ≤ n) (hp : 0 < p) (hH : n*p=H) (ht : 2*T ≤ H)
    (hdiv : f ∣ p) (hr : p ≤ 4*p') (hz : Interior z) (hv : Interior v)
    (hd : ‖z-v‖ ≤ 1/12) (hf : Fits f p (2*H) T z a b) :
    ∃ (l : Plan) (w : Triple) (a' : Sizes), l.length = n ∧ (∀ i, a i = a' i + l.count i*p) ∧
      Discrepancy l w 14 ∧ ‖w‖ ≤ 1 ∧ (∀ i, 1/6 ≤ w i) ∧ ‖w-v‖ ≤ 2*‖z-v‖ ∧
      Fits f p' H T v a' b := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hn' : (672:ℝ) ≤ n := by exact_mod_cast hn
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
    linarith [abs_le.mp (h₁ i),mul_le_mul hn' (hlo i) (by norm_num) (Nat.cast_nonneg n)]
  have hsum : ∑ i, y i = n := by
    unfold y
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum,
      hv.1,hf.left.sum_cast,hf.right.sum_cast,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith
  obtain ⟨m,hm,h₃⟩ := Targets.round h₂ hsum
  have h₄ (i : Fin 3) : |(m i:ℝ)-n*w i| ≤ 12 :=
    (abs_sub_le _ _ _).trans ((add_le_add (h₃ i) (h₁ i)).trans (by norm_num))
  obtain ⟨l,hl,hc,hdisc⟩ := exact_plan (by omega) hm h₄
  have herr (i : Fin 3) : |(a i:ℝ) - (m i:ℝ)*p - b i - ((H:ℝ)-T)*v i| ≤ 2*p := by
    have he' : (a i:ℝ) - (m i:ℝ)*p - b i - ((H:ℝ)-T)*v i = (y i-m i)*p := by
      unfold y
      field_simp
      ring
    rw [he',abs_mul,abs_of_pos hp',abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (h₃ i) hp'.le
  have hge (i : Fin 3) : b i+m i*p ≤ a i := by
    have hu : (672:ℝ)*p ≤ H := (mul_le_mul_of_nonneg_right hn' hp'.le).trans hH'.le
    have hu' : 2*p ≤ ((H:ℝ)-T)*v i := by
      linarith only [hu,ht',mul_le_mul_of_nonneg_left (hv.2 i)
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

end BorderRank.Steering.GoodPath
