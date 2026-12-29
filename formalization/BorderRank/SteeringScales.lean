import BorderRank.SteeringShrink

/-!
Dyadic parameters of Lemma E.4. All bounds hold with relative errors
R⁻³ on each of the four dimensions independently.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.Resize
open ThinMatmul.Border
universe u

variable {A m R H K M N V : ℕ}

theorem grow (h : 1 ≤ R) {j k : ℕ} (hjk : j ≤ k) : R^j ≤ R^k :=
  Nat.pow_le_pow_right h hjk

theorem absorb (h : 1 ≤ R) {a j k : ℕ} (ha : a ≤ R) (hjk : j < k) :
    a*R^j ≤ R^k := by
  have h' := Nat.mul_le_mul_right (R^j) ha
  rw [← pow_succ'] at h'
  exact h'.trans (grow h hjk)

set_option maxHeartbeats 450000 in
theorem concrete (hr : 32 ≤ R) (ha : 0 < A) (ha' : A ≤ R) (hm : m ≤ R)
    (hlo : R^200 ≤ 2*H) (hhi : H ≤ 2*R^200)
    (klo : R^230 ≤ K) (khi : K ≤ 8*R^230)
    (hsize : R^2 * (A*M) ≤ (R^2+1)*H)
    (ksize : R^2 * (A*m*N) ≤ (R^2+1)*K)
    (hv : R^150 ≤ V) :
    Bounds A m (R^2) (R^34) (R^50) (R^48) H K M N V := by
  have h : 1 ≤ R := by omega
  have h2 : 10 ≤ R^2 := (by omega : 10 ≤ R).trans (Nat.le_self_pow (by decide) _)
  have hs : (R^2+4)*(2*R^50) ≤ 4*R^52 := by
    apply (Nat.mul_le_mul_right _ (show R^2+4 ≤ 2*R^2 by omega)).trans
    rw [show 52 = 2+50 by decide,pow_add]
    exact le_of_eq (by ring)
  refine ⟨ha,h2,by positivity,grow h (by decide),?_,?_,?_,?_,hsize,ksize,?_,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha')).trans
    rw [← pow_succ',← pow_add]; exact grow h (by decide)
  · have := absorb h (by omega : 4 ≤ R) (by decide : 50 < 200)
    omega
  · have hs' : H+(R^50)^2 ≤ 3*R^200 := by
      rw [← pow_mul]
      have := grow h (by decide : 50*2 ≤ 200)
      omega
    apply (Nat.mul_le_mul_left _ hs').trans
    rw [← Nat.mul_assoc,Nat.mul_comm _ 3,Nat.mul_assoc,← pow_add]
    exact (absorb h (by omega) (by decide)).trans klo
  · rw [← pow_mul,← pow_add]; exact (grow h (by decide)).trans hv
  · have h₁ : R^2*(A*M) ≤ 4*R^202 := by
      apply hsize.trans
      apply (Nat.mul_le_mul (show R^2+1 ≤ 2*R^2 by omega) hhi).trans
      rw [show 202 = 2+200 by decide,pow_add]
      exact le_of_eq (by ring)
    rw [show A*R^2*m*M = m*(R^2*(A*M)) by ring]
    apply (Nat.mul_le_mul hm h₁).trans
    rw [← Nat.mul_assoc,Nat.mul_comm _ 4,Nat.mul_assoc,← pow_succ']
    exact (absorb h (by omega) (by decide)).trans klo
  · have h₁ : A*R^2 ≤ R^52 := (Nat.mul_le_mul_right _ ha').trans
      (by rw [← pow_succ'];exact grow h (by decide))
    have := absorb h (by omega : 10 ≤ R) (by decide : 52 < 200)
    omega
  · have h₁ : R^34*((R^2+4)*(2*R^50)) ≤ 4*R^230 := by
      apply (Nat.mul_le_mul_left _ hs).trans
      rw [← Nat.mul_assoc,Nat.mul_comm _ 4,Nat.mul_assoc,← pow_add]
      exact Nat.mul_le_mul_left _ (grow h (by decide))
    have h₂ := grow h (by decide : 50 ≤ 230)
    have h₃ := absorb h (by omega : 28 ≤ R) (by decide : 230 < 34+200)
    rw [pow_add] at h₃
    have h₄ := Nat.mul_le_mul_left (R^34) hlo
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc] at h₄
    omega

def near (R : ℕ) (x y : ℝ) : Prop :=
  (1-1/(R:ℝ)^3)*y ≤ x ∧ x ≤ (1+1/(R:ℝ)^3)*y

theorem basics {x y : ℝ} (hr : 32 ≤ R) (hy : 0 ≤ y) (h : near R x y) :
    y ≤ 2*x ∧ x ≤ 2*y := by
  have hR : (2:ℝ) ≤ R := by exact_mod_cast (show 2 ≤ R by omega)
  have h3 : (2:ℝ) ≤ (R:ℝ)^3 := hR.trans (le_self_pow₀ (by linarith) (by decide))
  have hv : (1:ℝ)/(R:ℝ)^3 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h3
  have := mul_le_mul_of_nonneg_right hv hy
  constructor <;> linarith [h.1,h.2]

theorem comparison {x z y : ℝ} (hr : 32 ≤ R) (hy : 0 ≤ y)
    (h : near R x y) (g : near R z y) :
    (R:ℝ)^2*z ≤ ((R:ℝ)^2+1)*x := by
  have hR : (3:ℝ) ≤ R := by exact_mod_cast (show 3 ≤ R by omega)
  have hp : (0:ℝ) < R := by linarith
  have h₂ : (1:ℝ) ≤ (R:ℝ)^2 := one_le_pow₀ (by linarith)
  have h₃ := mul_le_mul_of_nonneg_right hR (sq_nonneg (R:ℝ))
  calc
    _ ≤ (R:ℝ)^2*((1+1/(R:ℝ)^3)*y) := mul_le_mul_of_nonneg_left g.2 (sq_nonneg _)
    _ = ((R:ℝ)^2*(1+1/(R:ℝ)^3))*y := by ring
    _ ≤ (((R:ℝ)^2+1)*(1-1/(R:ℝ)^3))*y := by
      apply mul_le_mul_of_nonneg_right _ hy
      field_simp
      linarith
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h.1 (by positivity)

theorem dimensions (hr : 32 ≤ R) (ha : 0 < A) (ha' : A ≤ R) (hm : m ≤ R)
    {Λ : ℝ} (lo : 2 ≤ Λ) (hi : Λ ≤ 4)
    (h : near R H ((R:ℝ)^200)) (k : near R K (Λ*(R:ℝ)^230))
    (h' : near R ((A:ℝ)*M) ((R:ℝ)^200))
    (k' : near R ((A:ℝ)*m*N) (Λ*(R:ℝ)^230)) (hv : R^150 ≤ V) :
    Bounds A m (R^2) (R^34) (R^50) (R^48) H K M N V := by
  have hΛ : 0 ≤ Λ := by linarith
  have hh := basics hr (by positivity) h
  have kk := basics hr (by positivity) k
  have h₂ := mul_le_mul_of_nonneg_right lo (by positivity : 0 ≤ (R:ℝ)^230)
  have h₃ := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (R:ℝ)^230)
  apply concrete hr ha ha' hm _ _ _ _ _ _ hv
  · exact_mod_cast hh.1
  · exact_mod_cast hh.2
  · exact_mod_cast (by linarith [kk.1] : (R:ℝ)^230 ≤ (K:ℝ))
  · exact_mod_cast (by linarith [kk.2] : (K:ℝ) ≤ 8*(R:ℝ)^230)
  · exact_mod_cast comparison hr (by positivity) h h'
  · exact_mod_cast comparison hr (by positivity) k k'

end BorderRank.Steering.Resize
