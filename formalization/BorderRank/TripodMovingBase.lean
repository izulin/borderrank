import BorderRank.TripodThreshold
import BorderRank.AuxiliaryExist

/-! # Uniform parameters in the threshold window

We fix Q = 1000. We measure costs per selected coordinate rather
than per original factor. A block of b selected coordinates absorbs
rounding of the exponent and all wire dimensions.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Tripod.Moving
open Real Filter
universe u
variable {K : Type u} [Field K] {h : Arms}

def gap : ℝ := 0.000000000000000000000001
def e : ℝ := 0.000000000001
def b : ℕ := 1000000000000000000000000000000

theorem gap_pos : 0 < gap := by norm_num [gap]
theorem e_pos : 0 < e := by norm_num [e]
theorem e_sq : e^2 = gap := by norm_num [gap,e]
theorem b_pos : 0 < b := by norm_num [b]

theorem log_two : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at l
  exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]⟩

theorem pad {m n : ℕ} {P : Tensor K} (p : Exact P m) (h : m ≤ n) : Exact P n := by
  obtain ⟨f,hf⟩ := p
  let g : Maps K (unitTensor K n).shape (unitTensor K m).shape :=
    ⟨fun i => point (Fin.castLE h i),fun j => point (Fin.castLE h j),
     fun k => point (Fin.castLE h k)⟩
  have hg : g.act (unitTensor K n).val = (unitTensor K m).val := by
    funext i j k
    simp [g, Maps.act, point, unitTensor, ite_and]
    split_ifs <;> grind
  exact ⟨f.comp g,by rw [Maps.act_comp,hg,hf]⟩

theorem selected {n : ℕ} (hn : 0 < n) : 4 ≤ ((n*b:ℕ):ℝ)*gap := by
  rw [Nat.cast_mul,mul_assoc]
  have hb : (b:ℝ)*gap = 1000000 := by norm_num [gap,b]
  rw [hb]
  linarith only [show 1 ≤ (n:ℝ) by exact_mod_cast hn]

theorem names {B : ℕ} (hB : 4 ≤ (B:ℝ)*gap) : ∃ J : ℕ, 0 < J ∧
    999500*((B:ℝ)*gap) ≤ log J ∧ log J ≤ 999501*((B:ℝ)*gap) := by
  let v := 999500*((B:ℝ)*gap)
  let J := ⌈exp v⌉₊
  have he : 0 < exp v := exp_pos _
  have hl : exp v ≤ (J:ℝ) := Nat.le_ceil _
  have hp := he.trans_le hl
  refine ⟨J,by exact_mod_cast hp, (le_log_iff_exp_le hp).mpr hl,?_⟩
  have hu : (J:ℝ) < exp v + 1 := Nat.ceil_lt_add_one he.le
  have hh : (J:ℝ) ≤ 2*exp v := by
    linarith only [hu,one_le_exp_iff.mpr (show 0 ≤ v by unfold v;linarith)]
  apply le_trans (log_le_log hp hh)
  rw [log_mul (by norm_num) he.ne',log_exp]
  unfold v
  linarith only [hB,log_two.2]

theorem marking {B J : ℕ} (p : 0 < J) (hJ : log J ≤ 999501*((B:ℝ)*gap))
    (div : 1000 ∣ B) :
    ∃ D : ℕ, D ≤ B ∧ (D:ℝ) = 3*(B:ℝ)/1000 ∧
      (J:ℝ)^2 * (1+1/(1000:ℝ))^B ≤ (2:ℝ)^D := by
  obtain ⟨u,rfl⟩ := div
  refine ⟨3*u,by omega,by push_cast;ring,?_⟩
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast at hJ ⊢
  have hu := Nat.cast_nonneg (α := ℝ) u
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+1/1000)
  unfold gap at hJ
  linarith only [hJ,hu,mul_le_mul_of_nonneg_left hl hu,
    mul_le_mul_of_nonneg_left log_two.1 hu]

theorem b_dvd (n : ℕ) : 1000 ∣ n*b :=
  dvd_mul_of_dvd_right (by norm_num [b]) _

end BorderRank.Tripod.Moving
