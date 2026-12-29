import BorderRank.ExceptionalContact

/-! # Uniform perturbations of a contact ray -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Real Steering
universe u
variable {K : Type u} [Field K] {h : Arms} {x y : Triple} {e c t B : ℝ}

def Near (x y : Triple) (e : ℝ) := ∀ i, |x i-y i| ≤ e*y i

theorem pair_close (p : Pos y) (d : Near x y e) (pe : 0 ≤ e) (ue : e ≤ 1/8)
    (i : Leg) : |pairs x i - pairs y i| ≤ 3*e*pairs y i := by
  have l (j) : (1-e)*y j ≤ x j := by linarith only [abs_le.mp (d j)]
  have u (j) : x j ≤ (1+e)*y j := by linarith only [abs_le.mp (d j)]
  have a : 0 < 1-e := by linarith
  have b := p (i+1)
  have f := p (i+2)
  rw [abs_le,pairs,pairs]
  constructor
  · linarith only [mul_le_mul (l (i+1)) (l (i+2)) (mul_pos a f).le
      ((mul_pos a b).le.trans (l _)),mul_nonneg (show 0 ≤ e^2+e by positivity) (mul_pos b f).le]
  · linarith only [mul_le_mul (u (i+1)) (u (i+2)) ((mul_pos a f).le.trans (l _))
      (by positivity),mul_nonneg (show 0 ≤ e-e^2 by nlinarith) (mul_pos b f).le]

theorem total_close (p : Pos y) (d : Near x y e) (pe : 0 ≤ e) (ue : e ≤ 1/8) :
    |totalPair x - totalPair y| ≤ 3*e*totalPair y := by
  rw [← pairs_sum,← pairs_sum y]
  have q (i) := abs_le.mp (pair_close p d pe ue i)
  rw [abs_le];constructor <;> linarith only [q 0,q 1,q 2]

theorem mass_close (p : Pos y) (d : Near x y e) (pe : 0 ≤ e) (ue : e ≤ 1/8)
    (i : Leg) : |mass x i - mass y i| ≤ 12*e := by
  have lo : totalPair y / 2 ≤ totalPair x := by
    linarith only [abs_le.mp (total_close p d pe ue),mul_le_mul_of_nonneg_right ue p.total.le,
      p.total]
  have px := (half_pos p.total).trans_le lo
  have t := abs_le.mp (total_close p d pe ue)
  have u := abs_le.mp (pair_close p d pe ue i)
  have h : pairs y i ≤ totalPair y := (div_le_one p.total).mp (p.mass_le i)
  have h₁ := p.pair i
  have h₂ := p.total
  rw [abs_le]
  unfold mass
  constructor <;> field_simp <;>
    linarith only [mul_le_mul_of_nonneg_right t.1 h₁.le,mul_le_mul_of_nonneg_right t.2 h₁.le,
      mul_le_mul_of_nonneg_right u.1 h₂.le,mul_le_mul_of_nonneg_right u.2 h₂.le,
      mul_le_mul_of_nonneg_left lo (show 0 ≤ e * totalPair y by positivity),
      mul_le_mul_of_nonneg_left h (show 0 ≤ e * totalPair y by positivity)]

theorem weight_compare (p : Pos y) (d : Near x y e) (pe : 0 ≤ e) (ue : e ≤ 1/8) :
    Pos x ∧ W y/32 ≤ W x ∧ W x ≤ 32*W y := by
  have l (j) : y j ≤ 2*x j := by
    linarith only [abs_le.mp (d j),mul_le_mul_of_nonneg_right ue (p j).le,p j]
  have u (j) : x j ≤ 2*y j := by
    linarith only [abs_le.mp (d j),mul_le_mul_of_nonneg_right ue (p j).le,p j]
  have a : Pos x := fun j => by linarith only [l j,p j]
  have b := p 0
  have f := p 1
  have g := p 2
  have b' := a 0
  have f' := a 1
  have g' := a 2
  have lo : totalPair y ≤ 2*totalPair x := by
    linarith only [abs_le.mp (total_close p d pe ue),mul_le_mul_of_nonneg_right ue p.total.le,p.total]
  have hi : totalPair x ≤ 2*totalPair y := by
    linarith only [abs_le.mp (total_close p d pe ue),mul_le_mul_of_nonneg_right ue p.total.le,p.total]
  have he {α β : Triple} (pa : Pos α) (pb : Pos β) (hp : totalPair α ≤ 2*totalPair β)
      (ha : ∀ i, β i ≤ 2*α i) : W α ≤ 32 * W β := by
    have t := pow_le_pow_left₀ pa.total.le hp 2
    have v := mul_le_mul (mul_le_mul (ha 0) (ha 1) (pb 1).le (by linarith [pa 0]))
      (ha 2) (pb 2).le (by have := pa 0; have := pa 1; positivity)
    have b := pa 0
    have f := pa 1
    have g := pa 2
    have b' := pb 0
    have f' := pb 1
    have g' := pb 2
    change (totalPair α)^2/(4*α 0*α 1*α 2) ≤ 32*((totalPair β)^2/(4*β 0*β 1*β 2))
    field_simp
    linarith only [mul_le_mul t v (by positivity) (sq_nonneg _)]
  exact ⟨a, (div_le_iff₀' (by norm_num : (0:ℝ)<32)).mpr (he p a lo u), he a p hi l⟩

/-- Only the aspect ratio, the gap to the boundary, and a relative
error in the sides matter. The same lemma applies at the initial
scale M and the residual polylogarithmic scale. -/
structure Close (h : Arms) (x : Triple) (c t B : ℝ) : Prop where
  pos : 0 < c
  small : c ≤ 1/8
  low : ∀ i, 4*c ≤ z h i
  high : ∀ i, z h i ≤ 1/2-c
  time : 0 < t
  err : 0 ≤ B
  range : 12*(B/√t) ≤ c
  sides : Near x (fun i => side (z h) i * t) (B/√t)

def ray (h : Arms) (t : ℝ) : Triple := fun i => side (z h) i * t

theorem ray_pos (h : Arms) (pt : 0 < t) : Pos (ray h t) := by
  intro i
  have h₁ := z_pos h (i+1)
  have h₂ := z_pos h (i+2)
  unfold ray side
  positivity

theorem ray_mass (h : Arms) (pt : 0 < t) : mass (ray h t) = z h := by
  have z₀ := z_pos h 0
  have z₁ := z_pos h 1
  have z₂ := z_pos h 2
  have he : totalPair (ray h t) = 16*z h 0*z h 1*z h 2*t^2 := by
    norm_num [ray,totalPair,side,Fin.add_def]
    linear_combination 16*z h 0*z h 1*z h 2*t^2 * z_sum h
  funext i
  rw [mass,he,div_eq_iff (by positivity)]
  rcases leg_cases i with rfl|rfl|rfl <;> norm_num [pairs,ray,side,Fin.add_def] <;> ring

theorem ray_price (h : Arms) (pt : 0 < t) : W (ray h t) = t := by
  have e := (ray_pos h pt).log_side 0
  rw [ray_mass h pt] at e
  have z₁ := z_pos h 1
  have z₂ := z_pos h 2
  exact mul_left_cancel₀ (show side (z h) 0 ≠ 0 by change 4*z h 1*z h 2 ≠ 0; positivity) e

theorem Close.geometry (f : Close h x c t B) :
    Pos x ∧ t/32 ≤ W x ∧ W x ≤ 32*t ∧ (∀ i, 3*c ≤ mass x i) ∧ (∀ i, mass x i ≤ 1/2) ∧
    W x ≤ rate h x + 24000*B^2 := by
  have ht := f.time
  have he := div_nonneg f.err (sqrt_nonneg t)
  have ue : B/√t ≤ 1/8 := by linarith [f.small,f.range]
  obtain ⟨p,l,u⟩ := weight_compare (ray_pos h ht) f.sides he ue
  rw [ray_price h ht] at l u
  have e (i) : |mass x i-z h i| ≤ 12*(B/√t) := by
    simpa only [ray_mass h ht] using mass_close (ray_pos h ht) f.sides he ue i
  refine ⟨p,l,u,fun i => by linarith [abs_le.mp (e i),f.low i,f.range],
    fun i => by linarith [abs_le.mp (e i),f.high i,f.range],?_⟩
  have v := tangent p h e
  have z : 5*W x*(12*(B/√t))^2 ≤ 24000*B^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤5))
      (sq_nonneg _))
    rw [mul_pow,div_pow,sq_sqrt ht.le]
    field_simp
    linarith [sq_nonneg B]
  exact v.trans (add_le_add_right z _)

end BorderRank.Exceptional.Stop
