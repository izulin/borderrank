import BorderRank.Play
import BorderRank.TripodCapped

/-! Appendix C. Only the log gains, their dimension constraints,
and the terminal prices occur in the stopping estimate. Here we
convert that estimate to integral lengths and tensor conversions. -/
noncomputable section
namespace BorderRank.Tripod.Capped
open Walk Real Finset Density Steering
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u
variable {J M a : ℕ} {H : ℕ → ℝ} {m : ℕ → ℕ} {C d : ℝ}

structure LogGrid (C d : ℝ) (J M a : ℕ) (H : ℕ → ℝ) (m : ℕ → ℕ) where
  n : ℕ
  S : ℕ
  A : Size
  o : Leg
  c : Fin n → Triple
  P : ℝ
  Q : ℝ
  pn : 0 < n
  ps : 0 < S
  pp : 0 < P
  length : A 0+A 1+A 2 ≤ S
  plays : ∀ i, Play J M m (c i) A ⟨o,0⟩ P
  excess : ∀ i, 2 * exp ((1+labelFactor)*d) * Walk.cost symmetric (roundCap (c i)) ≤ Q * P
  growY : Sharing.Spaced Q (fun i => (roundCap (c i) 1:ℝ)^symmetric.Y)
  growZ : Sharing.Spaced Q (fun i => (roundCap (c i) 2:ℝ)^symmetric.Z)
  budget : (∑ i ∈ Ico J (J+M), 1 / H i^2) * S^2 ≤
    C * (n * (a:ℝ) * P)^2 * ray 1 d M

theorem LogGrid.realize (g : LogGrid C d J M a H m) :
    Nonempty (Grid C d J M a H m) := by
  choose D hd f using fun i => implement (g.plays i)
  let t := ∏ i, D i
  let w : Size := fun _ => t
  let b (i : Fin g.n) : Size := fun k => dim w k * roundCap (g.c i) k
  have ht : 0 < t := prod_pos fun i _ => hd i
  have pw : Positive w := fun _ => ht
  have dw := dim_pos pw
  have pb (i) : Positive (b i) := fun k => Nat.mul_pos (dw _) (roundCap_pos (g.c i) k)
  have cd (i) : D i ∣ t := dvd_prod_of_mem D (mem_univ i)
  have cf (i) : clears (D i) (b i) := by
    intro k
    refine dvd_mul_of_dvd_left ?_ _
    unfold dim
    split_ifs <;> exact dvd_mul_of_dvd_left (cd i) _
  have cw := cost_pos symmetric dw
  refine ⟨⟨g.n,g.S,g.A,w,g.o,b,
    fun i => g.P/Walk.cost symmetric (roundCap (g.c i)),g.P,g.Q,g.pn,g.ps,g.pp,pw,pb,
    g.length,?_,?_,?_,?_,?_,g.budget⟩⟩
  · intro i
    apply f i w (b i) pw (pb i) (fun _ => cd i) (cf i)
    intro k
    simp [b,asState,logDim]
  · intro i
    dsimp only [b]
    rw [cost_mul]
    have h := cost_pos symmetric (roundCap_pos (g.c i))
    exact le_of_eq (by field_simp)
  · intro i
    dsimp only [b]
    rw [cost_mul,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (g.excess i) cw.le).trans_eq (by ring)
  · intro i j h
    dsimp only [b]
    rw [Nat.cast_mul,Nat.cast_mul,mul_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (g.growY i j h) (by positivity)
  · intro i j h
    dsimp only [b]
    rw [Nat.cast_mul,Nat.cast_mul,mul_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (g.growZ i j h) (by positivity)

def LargeList (C : ℝ) : Prop :=
  ∀ (d : ℝ) (J M a : ℕ) (H : ℕ → ℝ) (m : ℕ → ℕ),
    1 ≤ d → 1 ≤ J → 1 ≤ M → 1 ≤ a →
    (∀ i ∈ Ico J (J+M), 1 ≤ H i) →
    (∀ i ∈ Ico J (J+M), (m i : ℝ) ≤ 2*a*exp (rate*i)*H i) →
    C * ray 1 d M < ∑ i ∈ Ico J (J+M), 1 / H i^2 →
    Nonempty (LogGrid C d J M a H m)

variable {K : Type u} [Field K] [Infinite K]
theorem capped_of (s : Contact K symmetric) (li : ∀ i,s.Li i) (pc : 0 ≤ C) (stop : LargeList C) :
    s.Capped (C * (4*labelFactor)^2) := by
  intro X Y a b pa pb px py c q hq J M pj
  have pd : 1 ≤ s.penalty Y b := (s.gap_ge py).trans
    (le_add_of_nonneg_right (mul_nonneg symmetric.Apos.le (sqrt_nonneg _)))
  by_cases zm : M = 0
  · subst M; simp [ray]
  obtain ⟨f⟩ := factors s li px py pb
  let m (i) := slots K a i (q i)
  let H (i) := overhead K i (q i)
  have good (i) (mem : i ∈ Ico J (J+M)) := hq i (pj.trans (mem_Ico.mp mem).1)
  by_cases cheap : (∑ i ∈ Ico J (J+M), 1 / H i^2) ≤ C * ray 1 (s.penalty Y b) M
  · refine cheap.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have h : 1 ≤ s.ratio X Y a b :=
        (one_le_div (by positivity : 0 < (b:ℝ)*s.f Y)).mpr (s.price c)
      exact (le_mul_of_one_le_right pc (one_le_pow₀
        (by linarith [labelFactor_ge] : 1 ≤ 4*labelFactor))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
    unfold ray
    have : 0 < s.penalty Y b := by linarith
    exact mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (by positivity)))
  obtain ⟨z⟩ := stop (s.penalty Y b) J M a H m pd pj (by omega) pa
    (fun i hi => s.overhead_ge i _ (good i hi).1)
    (fun i hi => slots_small K (good i hi).1 (good i hi).2) (not_le.mp cheap)
  obtain ⟨g⟩ := z.realize
  have u := g.volume s li f.pv (f.center_slack py)
    (W:=f.W) (fun i hi => convert_slots f c (good i hi).1)
  exact g.mass pc pd f.pv u (f.gain px py pb a)

end BorderRank.Tripod.Capped
