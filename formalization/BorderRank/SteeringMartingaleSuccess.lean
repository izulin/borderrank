import BorderRank.SteeringMartingaleRoute

/-!
# Success of the actual square schedule

All thresholds below are independent of the starting size, field,
and initial output. No approximation, moment or randomness hypothesis
remains on a route.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath
open Clock Real Finset Phase

def minimumScale : ℝ :=
  max (2*(8*(19*Move.phaseConstant thirds 64 204+2*64^2)*(160*64))^5)
    (8*allowance thirds 204*204)

theorem price_thirds (i : Fin 3) : prices thirds i = 3/4 := by
  norm_num [prices,side,thirds]

theorem prices_le : ‖prices thirds‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [price_thirds]
  norm_num

theorem seed_coordinate (x : Position) (hx : ∀ i, x.gain i = 0) :
    ‖coordinate thirds x‖ ≤ 2 := by
  have h : proj thirds x.gain = 0 := by ext i;simp [proj,dot,hx]
  rw [coordinate,h,zero_add]
  apply le_trans (norm_sub_le _ _)
  have h₁ := norm_simplex thirds_interior.1 thirds_interior.lo
  linarith [Move.unit_le x.out]

theorem seed_charge {q B : ℝ} (hq : 4 ≤ q) (hB : 1 ≤ B)
    (x : Position) (hx : ∀ i, x.gain i = 0) :
    charge (prices thirds) (q^5) B (q^5) (weight 0 0 q) (Move.start thirds x) ≤ 1/8 := by
  have hp : 0 < q := by linarith
  have hB' : 0 < B := by linarith
  have h₁ (i : Fin 3) : weight 0 0 q * ((Move.start thirds x).y i/q^5)^2 ≤ 1/48 := by
    have hi := (coord_le _ i).trans (seed_coordinate x hx)
    change weight 0 0 q * (coordinate thirds x i/q^5)^2 ≤ 1/48
    rw [weight,zero_mul,add_zero,div_pow]
    field_simp
    have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at h
    linarith only [h,pow_le_pow_left₀ (by norm_num) hq 6]
  have h₂ : shape (q^5) (weight 0 0 q) (Move.start thirds x) ≤ 1/16 := by
    rw [shape,Fin.sum_univ_three]
    linarith only [h₁ 0,h₁ 1,h₁ 2]
  have h₃ : |quad (prices thirds) (coordinate thirds x)| ≤ 48 := by
    rw [quad_neg_price,abs_neg,← gain_self]
    apply le_trans (dot_le _ _)
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left prices_le (by norm_num : (0:ℝ) ≤ 3))
      (gain_le _ _) (norm_nonneg _) (by norm_num))
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (seed_coordinate x hx) 2]
  have h₄ : |error (prices thirds) (q^5) (q^5) (Move.start thirds x) / B| ≤ 1/4 := by
    have he : (Move.start thirds x).price = 0 := by simp [Move.start,Move.read,dot,hx]
    rw [abs_div,abs_of_pos hB']
    apply le_trans (div_le_self (abs_nonneg _) hB)
    simp only [error,he,paid,sub_self,zero_div,zero_sub,potential,abs_neg]
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*q^5),div_le_iff₀ (by positivity)]
    apply h₃.trans
    linarith only [pow_le_pow_left₀ (by norm_num) hq 5]
  unfold charge clip
  apply le_trans (add_le_add h₂ (min_le_right _ _))
  have hv := pow_le_pow_left₀ (abs_nonneg _) h₄ 2
  rw [sq_abs] at hv
  linarith only [hv]

theorem seed_wire {d : ℕ} (hd : 1000000 ≤ d)
    (x : Position) (hx : ∀ i, x.gain i = 0) :
    wireCharge (Move.rate (1/6/8)/2) d 0 x ≤ 1/8 := by
  simp only [wireCharge,hx,Nat.cast_zero,mul_zero,zero_sub,neg_zero,exp_zero,mul_one,
    Fin.sum_univ_three,exp_neg]
  have he : 24 ≤ exp (Move.rate (1/6/8)/2*d) := by
    apply le_trans _ (add_one_le_exp _)
    have h₁ : (1000000:ℝ) ≤ d := by exact_mod_cast hd
    linarith only [mul_le_mul rate_lower h₁ (by norm_num) (by linarith [rate_lower])]
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 24) he
  rw [one_div] at hu
  linarith

variable {n k₀ d : ℕ} {S : Schedule} {p : Route n k₀} {B : ℝ}

theorem Build.success (b : Build p S d B)
    (hk : 200 ≤ k₀) (hd : 1000000 ≤ d) (hB : 11000000 ≤ B)
    (hR : minimumScale ≤ (R k₀:ℝ)) (x : Position) (hx : ∀ i, x.gain i = 0) :
    1/4 ≤ value S p.N 0 x := by
  have hB' : 1 ≤ B := by linarith
  obtain ⟨hε,he,hl⟩ := p.err_bounds hk (show 10 ≤ d by omega)
  have hp (j : ℕ) (hj : j ≤ p.N) : 0 < p.r j :=
    lt_of_lt_of_le (by norm_num) (phase_root_lower p hk hj).1
  obtain ⟨hscale,hallow⟩ := max_le_iff.mp hR
  apply favorable (L := 64) (E := 204) (C := Move.phaseConstant thirds 64 204)
    b.kernel p.delta_pos b.rate (by norm_num) (fun _ => by norm_num [thirds])
    thirds_total (fun i => by rw [price_thirds];norm_num) b.accept hp
    (fun _ hj => p.step hk hj) (by norm_num) hB' le_rfl le_rfl zero_le_one hε he
    (by norm_num) rfl b.planned _ _ _ _ x _ _
  · by_contra! h
    have h₁ := pow_lt_pow_left₀ h (hp _ le_rfl).le (by decide : 5 ≠ 0)
    linarith only [h₁,hscale,(phase_root_lower p hk (j := p.N) le_rfl).2]
  · simp
  · unfold Move.residualScale
    linarith only [hB,prices_le]
  · apply le_trans (mul_le_mul_of_nonneg_left hl (allowance_nonneg _ (by norm_num)))
    have h₁ : 0 < (R k₀:ℝ) := by unfold R;positivity
    field_simp
    linarith only [hallow]
  · exact seed_charge (phase_root_lower p hk (Nat.zero_le _)).1 hB' x hx
  · rw [b.first,b.rate,b.seed,Route.first,p.start,Nat.sub_self]
    exact seed_wire hd x hx

theorem success_exists (p : Route n k₀)
    (hk : 200 ≤ k₀) (hd : 1000000 ≤ d) (hB : 11000000 ≤ B)
    (hR : minimumScale ≤ (R k₀:ℝ)) :
    ∃ S : Schedule, Nonempty (Build p S d B) ∧
      ∀ x : Position, (∀ i, x.gain i = 0) → 1/4 ≤ value S p.N 0 x := by
  obtain ⟨S,⟨b⟩⟩ := build_exists p hk (by omega : 10 ≤ d) B
  exact ⟨S,⟨b⟩,b.success hk hd hB hR⟩

end BorderRank.Steering.GoodPath
