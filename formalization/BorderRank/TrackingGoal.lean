import BorderRank.TrackingCollision

/-! The last interval of targets. All sites there can be completed
using the thin threshold estimate. The stopping value chooses the
largest available score. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking.Terrain
open Real Steering Finset
open scoped Classical
variable {s : Terrain} {d j n i : ℕ} {x : Position} {t : ℤ}

structure Finish (s : Terrain) (d : ℕ) (t : ℤ) (i n : ℕ) (x : Position) : Prop where
  score : i < s.N
  price : |s.price x-n*log 2| ≤ d*10^12
  ratio : |s.long x| ≤ 10^9*s.k
  test : s.detects i s.k t x
  low : (s.k:ℝ)^2 ≤ s.due i n (s.toll t)
  high : s.due i n (s.toll t) ≤ 16*(s.k:ℝ)^2

def award (s : Terrain) (d : ℕ) (t : ℤ) (n : ℕ) (x : Position) :=
  (range (s.N+1)).sup' ⟨0,mem_range.mpr (by omega)⟩
    (fun i => if s.Finish d t i n x then s.score i else 0)

theorem optimal (s : Terrain) (d : ℕ) (t : ℤ) (n : ℕ) (x : Position) :
    s.award d t n x = 0 ∨ ∃ i, s.Finish d t i n x ∧ s.award d t n x = s.score i := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup'
    (show (range (s.N+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
    (fun i => if s.Finish d t i n x then s.score i else 0)
  by_cases h : s.Finish d t i n x
  · rw [ite_eq_left h] at e; exact .inr ⟨i,h,e⟩
  rw [ite_eq_right h] at e
  exact .inl e

theorem bounded_award (s : Terrain) (d : ℕ) (t : ℤ) (n : ℕ) (x : Position) :
    s.award d t n x ∈ Set.Icc (0:ℝ) 1 := by
  rcases s.optimal d t n x with h|⟨i,_,h⟩
  · rw [h]; exact ⟨le_rfl,zero_le_one⟩
  rw [h];exact s.bounded i

theorem Finish.earns (h : s.Finish d t i n x) : s.score i ≤ s.award d t n x := by
  have e := h.score
  unfold award
  apply le_trans _ (Finset.le_sup' (fun i => if s.Finish d t i n x then s.score i else 0)
    (mem_range.mpr (show i < s.N+1 by omega)))
  simp [h]

theorem Safe.terminal (w : s.Safe d j s.k n x)
    (hi : i ∈ Ico j (j+s.k*s.k)) (ht : t ∈ s.zone j s.k x) :
    s.Finish d t i n x := by
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  have hh := b.trans_le w.space
  have h := s.drift j i a hh.le
  have u := s.clock j i a hh.le
  have e : (i:ℝ)-j ≤ (s.k:ℝ)^2 := by
    have e' : (i:ℝ) ≤ j+s.k*s.k := by exact_mod_cast b.le
    linarith
  have ij : (j:ℝ) ≤ i := by exact_mod_cast a
  have ws : 0 ≤ s.width j-s.width i ∧ s.width j-s.width i ≤ 2*s.k := by
    constructor <;> apply le_of_mul_le_mul_left _ s.kpos <;>
      linarith only [h,e,mul_nonneg s.slope.1.le (sub_nonneg.mpr ij)]
  rw [zone,mem_grid] at ht
  have v : |s.p*(s.toll t-s.center j x)| ≤ 10^12*s.k := by
    rw [abs_mul,abs_of_nonneg s.ppos]
    exact (mul_le_of_le_one_left (abs_nonneg _) s.pSmall).trans ht
  have r := w.low
  have a' := w.high
  have bl : 10^12*(s.k:ℝ) ≤ (s.k:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left s.kBig s.kpos.le,s.kpos]
  refine ⟨hh,w.drift,w.ratio,?_,?_,?_⟩
  · unfold detects center
    unfold toll center at ht
    rw [abs_le]
    constructor <;>linarith only [abs_le.mp ht,ws,s.kpos]
  · unfold due at r ⊢
    linarith only [ij,bl,u,r,abs_le.mp v]
  unfold due at a' ⊢
  linarith only [e,bl,u,a',abs_le.mp v,sq_nonneg (s.k:ℝ)]

def total (s : Terrain) (j l : ℕ) := ∑ i ∈ Ico j (j+l*s.k), s.score i

theorem total_nonneg (s : Terrain) (j l : ℕ) : 0 ≤ s.total j l :=
  sum_nonneg (fun i _ => (s.bounded i).1)

theorem Safe.last (w : s.Safe d j s.k n x) :
    s.total j s.k / s.k ≤ ∑ t ∈ s.zone j s.k x, s.award d t n x := by
  let T := s.zone j s.k x
  have hk : 0 < s.k := Nat.cast_pos.mp s.kpos
  have z (t : ℤ) (ht : t ∈ T) : s.total j s.k ≤ (s.k:ℝ)^2 * s.award d t n x := by
    have h := sum_le_sum (s:=Ico j (j+s.k*s.k))
      (fun i hi => (w.terminal hi ht).earns)
    simpa [total,sq,mul_assoc] using h
  have e := sum_le_sum z
  rw [sum_const,nsmul_eq_mul,← mul_sum] at e
  have h := (mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (s.count _))
    (s.total_nonneg j s.k)).trans e
  rw [div_le_iff₀ s.kpos]
  apply le_of_mul_le_mul_left _ s.kpos
  unfold T at h
  linarith only [h]

end BorderRank.Tracking.Terrain
