import BorderRank.TrackingContinue

/-! The stopping estimate by induction on the number of scales.
Each scale uses one unbiased run and one correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tracking.Terrain
open Real Steering Finset
open scoped Classical
variable {s : Terrain} {d j l n : ℕ} {x : Position}

def fraction (ε : ℝ) := 1/(4*(1+collision ε))

theorem fraction_pos {ε : ℝ} (e : 0 < ε) : 0 < fraction ε := by
  have := collision_pos e
  unfold fraction
  positivity

theorem fraction_le {ε : ℝ} (e : 0 < ε) :
    fraction ε ≤ 1 ∧ fraction ε * collision ε ≤ 1/4 := by
  have := collision_pos e
  unfold fraction
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  constructor <;> linarith

theorem parts (s : Terrain) (j l : ℕ) :
    ∑ i ∈ range s.b, s.total (s.start j l i) l = s.total j (s.b*l) := by
  let f : ℕ → ℝ := fun j => ∑ i ∈ range j, s.score i
  have e (i : ℕ) : s.total (s.start j l i) l =
      f (s.start j l (i+1)) - f (s.start j l i) := by
    rw [total,sum_Ico_eq_add_neg _ (Nat.le_add_right ..),sub_eq_add_neg]
    simp only [f,start,Nat.succ_mul,Nat.add_assoc]
  simp_rw [e]
  rw [sum_range_sub (fun i => f (s.start j l i)),total,sum_Ico_eq_add_neg _ (Nat.le_add_right ..)]
  simp only [f,start,zero_mul,add_zero,Nat.mul_assoc,sub_eq_add_neg]

theorem Safe.level {r D : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (w : s.Safe d j (s.b*l) n x) (kl : s.k ≤ l)
    (next : ∀ {i u z}, s.Safe (d+1) i l u z →
      c*s.total i l ≤ ∑ t ∈ s.zone i l z, s.reward D r u z t) :
    (fraction s.ε/8*c)*s.total j (s.b*l) ≤
      ∑ t ∈ s.zone j (s.b*l) x, s.reward D (r+2) n x t := by
  have p := s.slope.1
  obtain ⟨a⟩ : Nonempty (Pattern s.g.z s.A.r) := by
    simpa using pattern_exists s.g s.c (by norm_num : |(0:ℝ)| ≤ 1/8) s.large
  let q := fun i => c*s.total (s.start j l i) l/2
  have pq (i : ℕ) : 0 ≤ c*s.total (s.start j l i) l :=
    mul_nonneg hc (s.total_nonneg _ _)
  have h := w.rest kl le_rfl
  apply le_trans _ (Scan.hits (s.zone j (s.b*l) x) a
    (fraction_pos p).le (fraction_le p).1 (fraction_le p).2
    (s.testAt j l n x) (w.mono kl) (by omega)
    (fun t i => s.detects (s.start j l i) l t) q
    (fun i _ => div_nonneg (pq i) (by norm_num))
    (s.bounded_award D) (r+1) x
    (fun i hi => w.good_test kl a (pq i) hi (fun z u => next u))
    (fun _ _ hi hj => w.collide kl a _ hi hj.le))
  unfold q
  rw [← sum_div,← mul_sum,s.parts]
  exact le_of_eq (by ring)

def proportion (ε : ℝ) (D : ℕ) := (fraction ε / 8)^D

theorem proportion_pos {ε : ℝ} (e : 0 < ε) (D : ℕ) : 0 < proportion ε D :=
  pow_pos (div_pos (fraction_pos e) (by norm_num)) _

theorem Safe.returned (r : ℕ)
    (w : s.Safe d j (s.radius r) n x) :
    (proportion s.ε r / s.k)*s.total j (s.radius r) ≤
      ∑ t ∈ s.zone j (s.radius r) x, s.reward (d+r) (2*r) n x t := by
  induction r generalizing d j n x with
  | zero =>
    rw [show s.radius 0 = s.k by simp [radius]] at w ⊢
    simpa [reward,proportion,Arena.value,div_eq_mul_inv,mul_comm] using w.last
  | succ r ih =>
    have a : s.radius (r+1) = s.b*s.radius r := by rw [radius,radius,pow_succ',mul_assoc]
    rw [a] at w ⊢
    rw [show d+(r+1)=d+1+r by omega,show 2*(r+1)=2*r+2 by omega,
      show proportion s.ε (r+1)/s.k = fraction s.ε/8*(proportion s.ε r/s.k) by
        rw [proportion,proportion,pow_succ'];ring]
    apply w.level (div_nonneg (proportion_pos s.slope.1 r).le (Nat.cast_nonneg _))
      (s.radius_ge r)
    intro i u z h
    exact ih h

end BorderRank.Tracking.Terrain
