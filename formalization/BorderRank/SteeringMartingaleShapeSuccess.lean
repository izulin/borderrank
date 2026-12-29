import BorderRank.SteeringMartingaleShapeConstants

/-! # Positive survival probability, uniformly on a compact set of shapes -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering.GoodPath.Shape
open Clock Real Finset Phase

theorem seed_coordinate (g : Direction) (x : Position) (hx : ∀ i, x.gain i = 0) :
    ‖coordinate g.z x‖ ≤ 2 := by
  have h : proj g.z x.gain = 0 := by ext i;simp [proj,dot,hx]
  rw [coordinate,h,zero_add]
  apply le_trans (norm_sub_le _ _)
  linarith [Move.unit_le x.out,g.small]

theorem seed_charge (g : Direction) {q B a δ : ℝ} (hq : 4 ≤ q) (hB : g.Bmin ≤ B)
    (ha : 0 ≤ a) (hδ' : δ ≤ 1)
    (x : Position) (hx : ∀ i, x.gain i = 0) :
    charge (prices g.z) (q^5) B (q^5) (weight a δ q) (Move.start g.z x) ≤ 1/8 := by
  have hp : 0 < q := by linarith
  have hB' : 0 < B := zero_lt_one.trans_le (g.Bmin_ge.trans hB)
  have h₁ (i : Fin 3) : weight a δ q * ((Move.start g.z x).y i/q^5)^2 ≤ 1/48 := by
    have hi := (coord_le _ i).trans (seed_coordinate g x hx)
    change weight a δ q * (coordinate g.z x i/q^5)^2 ≤ 1/48
    apply le_trans (mul_le_mul_of_nonneg_right (weight_bound ha hδ' (by linarith : 1 ≤ q))
      (sq_nonneg _))
    rw [div_pow]
    field_simp
    have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at h
    linarith only [h,pow_le_pow_left₀ (by norm_num) hq 5]
  have h₂ : shape (q^5) (weight a δ q) (Move.start g.z x) ≤ 1/16 := by
    rw [shape,Fin.sum_univ_three]
    linarith only [h₁ 0,h₁ 1,h₁ 2]
  have h₃ : |quad (prices g.z) (coordinate g.z x)| ≤ B := by
    rw [quad_neg_price,abs_neg,← gain_self]
    apply le_trans (dot_le _ _)
    apply le_trans (mul_le_mul_of_nonneg_left (gain_le _ _) (by positivity))
    have he : 48*pBound g.c ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (seed_coordinate g x hx) 2) (norm_nonneg (prices g.z)),g.price_le,he]
  have h₄ : |error (prices g.z) (q^5) (q^5) (Move.start g.z x) / B| ≤ 1/4 := by
    have he : (Move.start g.z x).price = 0 := by simp [Move.start,Move.read,dot,hx]
    rw [abs_div,abs_of_pos hB',div_le_iff₀ hB']
    simp only [error,he,paid,sub_self,zero_div,zero_sub,potential,abs_neg]
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*q^5),div_le_iff₀ (by positivity)]
    apply h₃.trans
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 ≤ q) 5) hB'.le]
  unfold charge clip
  apply le_trans (add_le_add h₂ (min_le_right _ _))
  have hv := pow_le_pow_left₀ (abs_nonneg _) h₄ 2
  rw [sq_abs] at hv
  linarith only [hv]

theorem seed_wire (g : Direction) {d : ℕ} (hd : 24 ≤ g.κ*d)
    (x : Position) (hx : ∀ i, x.gain i = 0) :
    wireCharge g.κ d 0 x ≤ 1/8 := by
  simp only [wireCharge,hx,Nat.cast_zero,mul_zero,zero_sub,neg_zero,exp_zero,mul_one,
    Fin.sum_univ_three,exp_neg]
  have he : 24 ≤ exp (g.κ*d) := by
    apply le_trans _ (add_one_le_exp _)
    linarith
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 24) he
  rw [one_div] at hu
  linarith

variable {n k₀ d : ℕ} {S : Schedule} {p : Route n k₀} {B a δ : ℝ} {g : Direction}

theorem Build.success (b : Build g p S d B a δ)
    (hk : g.kmin ≤ k₀) (hd : g.dmin ≤ d) (hB : g.Bmin ≤ B)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ' : δ ≤ g.δmax)
    (x : Position) (hx : ∀ i, x.gain i = 0) :
    1/4 ≤ value S p.N 0 x := by
  obtain ⟨hg,hw,hscale,hallow⟩ := g.large_bounds hk hd
  obtain ⟨hε,he,hl⟩ := p.err_bounds hg.scale hg.seed
  have hp (j : ℕ) (hj : j ≤ p.N) : 0 < p.r j :=
    lt_of_lt_of_le (by norm_num) (phase_root_lower p hg.scale hj).1
  apply favorable (L := 64) (E := 204) (C := Move.phaseConstant g.z 64 204)
    b.kernel p.delta_pos b.rate g.pos g.positive g.normalized g.price_nonneg b.accept hp
    (fun _ hj => p.step hg.scale hj) (by norm_num) (g.Bmin_ge.trans hB)
    ha hδ (hδ'.trans g.δmax_le) hε he (by norm_num) rfl b.planned _ (g.weight_ok hδ hδ') _ _ x _ _
  · by_contra! h
    have h₁ := pow_lt_pow_left₀ h (hp _ le_rfl).le (by decide : 5 ≠ 0)
    linarith only [h₁,hscale,(phase_root_lower p hg.scale (j := p.N) le_rfl).2]
  · unfold Move.residualScale
    have hu : 16*(3072*pBound g.c*204) ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hB)
    linarith only [hu,g.price_le]
  · apply le_trans (mul_le_mul_of_nonneg_left hl (allowance_nonneg _ (by norm_num)))
    have h₁ : 0 < (R k₀:ℝ) := by unfold R;positivity
    field_simp
    linarith only [hallow]
  · exact seed_charge g (phase_root_lower p hg.scale (Nat.zero_le _)).1 hB ha
      (hδ'.trans g.δmax_le) x hx
  · rw [b.first,b.rate,b.seed,Route.first,p.start,Nat.sub_self]
    exact seed_wire g hw x hx

theorem success_exists (g : Direction) (p : Route n k₀)
    (hk : g.kmin ≤ k₀) (hd : g.dmin ≤ d) (hB : g.Bmin ≤ B)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ' : δ ≤ g.δmax) :
    ∃ S : Schedule, Nonempty (Build g p S d B a δ) ∧
      ∀ x : Position, (∀ i, x.gain i = 0) → 1/4 ≤ value S p.N 0 x := by
  obtain ⟨S,⟨b⟩⟩ := build_exists p (g.large_bounds hk hd).1 B ha hδ
  exact ⟨S,⟨b⟩,b.success hk hd hB ha hδ hδ'⟩

end BorderRank.Steering.GoodPath.Shape
