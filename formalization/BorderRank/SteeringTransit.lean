import BorderRank.SteeringExecute

/-! Deterministic conversions between successive clock intervals. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Resize Real
universe u
variable {F : Type u} [Field F] {J H K M N R : ℕ} {X Y b c Λ : ℝ} {s v : Sizes}
    {x y : Position} {β : Type} {U : β → Tensor F} {G : β → ℝ} {z : β}

theorem double_wire (hY : Y ≤ X-log 2) (h : ∀ i, y.gain i ≤ x.gain i) (i : Fin 3) :
    actual Y y i ≤ actual X x i/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  have ht := add_le_add hY (h i)
  have h₁ := exp_monotone (show Y+y.gain i+log 2 ≤ X+x.gain i by linarith)
  rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2)] at h₁
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos _).le)
    (by norm_num : (0:ℝ) ≤ 2)).trans h₁

theorem double_step (hY : Y ≤ X-log 2) (h : ∀ i, y.gain i ≤ x.gain i)
    (ho : y.out=x.out) (hz : U z=station F s (actual Y y) y.out H (2*K))
    (hc : c ≤ G z) :
    Stock.convert (station F s (actual X x) x.out H K) U c G 0 := by
  apply Stock.unary _ z
  intro m
  refine ⟨m,by rw [add_zero];exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m),?_⟩
  rw [hz,ho]
  exact (double_station F m _ _ _ _ _).trans
    (independently _ (trim F _ (fun _ _ => le_rfl) (double_wire hY h)))

def reduction (R : ℕ) := 100 / (R:ℝ)^2

theorem scale_bound (hR : 2^200 ≤ R) :
    exp (-(reduction R)) ≤ 1-50/(R:ℝ)^2 := by
  have h : 10 ≤ (R:ℝ) := by exact_mod_cast (show 10 ≤ R by omega)
  apply discount (by unfold reduction; positivity)
  · exact (div_le_one (by positivity)).mpr (by nlinarith)
  · unfold reduction; exact le_of_eq (by ring)

theorem scale_wire (hR : 2^200 ≤ R) (hY : Y ≤ X+30*log 2-reduction R)
    (h : ∀ i, y.gain i ≤ x.gain i) (hw : ∀ i, R^150 ≤ actual X x i)
    (hu : ∀ i, (1-5/(R:ℝ)^2)*actual X x i*2^30 ≤ v i) (i : Fin 3) :
    actual Y y i ≤ v i := by
  have hr : 10 ≤ R := by omega
  have hr' : 10 ≤ (R:ℝ) := by exact_mod_cast hr
  have ht := exp_monotone (show Y+y.gain i ≤ -(reduction R)+(X+x.gain i)+30*log 2 by
    linarith [h i])
  rw [exp_add _ (30*log 2),exp_add (-(reduction R)),show exp (30*log 2)=2^30 by
    rw [show (30:ℝ)=(30:ℕ) by norm_num,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]] at ht
  have hx := sharp_floor (P:=R^2) (Nat.one_le_pow _ _ (by omega))
    ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 150)).trans (hw i))
    (Nat.lt_floor_add_one (exp (X+x.gain i))).le
  rw [Nat.cast_pow] at hx
  have hd : 0 ≤ 1-5/(R:ℝ)^2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
  have hd' : 1-50/(R:ℝ)^2 ≤ (1-5/(R:ℝ)^2)*(1-1/(R:ℝ)^2) := by
    field_simp; nlinarith
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply ((Nat.floor_le (exp_pos _).le).trans ht).trans
  apply le_trans _ (hu i)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_right ((scale_bound hR).trans hd') (exp_pos _).le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx hd

theorem scale_credit (hR : 2^200 ≤ R) (hg : 0 ≤ G z ∧ G z ≤ b)
    (hc : c ≤ exp (-(reduction R))*G z/2^1000) {j : ℕ}
    (hj : (J:ℝ)*(1-42/(R:ℝ)^2)/2^1000-2*(R:ℝ)^100 ≤ j) :
    J*c ≤ j*G z+2*(R:ℝ)^100*b := by
  have ht := (scale_bound hR).trans
    (show (1:ℝ)-50/(R:ℝ)^2 ≤ 1-42/(R:ℝ)^2 from sub_le_sub_left
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _)
  have h₀ := hc.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht hg.1) (by positivity))
  have h₁ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg J)
  have h₂ := mul_le_mul_of_nonneg_right hj hg.1
  rw [sub_mul,div_mul_eq_mul_div, mul_assoc] at h₂
  rw [← mul_div_assoc] at h₁
  exact h₁.trans ((sub_le_iff_le_add.mp h₂).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hg.2 (by positivity))))

theorem scale_step [Infinite F] (hr : 2^200 ≤ R)
    (lo : 2 ≤ Λ) (hi : Λ ≤ 4)
    (h : near R H ((R:ℝ)^200)) (k : near R K (Λ*(R:ℝ)^230))
    (h' : near R M (((R:ℝ)/2)^200))
    (k' : near R N (Λ*((R:ℝ)/2)^230)) (hw : ∀ i, R^150 ≤ actual X x i)
    (hs : Slack s v x.out M N (2^2200))
    (hY : Y ≤ X+30*log 2-reduction R)
    (hy : ∀ i, y.gain i ≤ x.gain i) (ho : y.out=x.out)
    (hz : U z=station F v (actual Y y) y.out (M-2*2^2200) N)
    (hg : 0 ≤ G z ∧ G z ≤ b)
    (hc : c ≤ exp (-(reduction R))*G z/2^1000) :
    Stock.convert (station F s (actual X x) x.out H K) U c G (2*(R:ℝ)^100*b) := by
  apply Stock.unary _ z
  intro m
  obtain ⟨j,u,hj,hu,d⟩ := new_scale F hr lo hi h k h' k' hw hs m
  refine ⟨j,scale_credit hr hg hc hj,?_⟩
  rw [hz,ho]
  exact d.trans (independently _ (trim F _ (fun _ _ => le_rfl) (scale_wire hr hY hy hw hu)))

end BorderRank.Steering
