import BorderRank.ExceptionalBudget

/-! # Both exceptional-size assertions from finite hitting estimates

The remaining steering problem is stated on real triples, integer sizes
and finite split trees only. It has no field parameter and no spectral
or tensor assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Real Steering Filter MeasureTheory
universe u
variable {E I : Type} [MeasureSpace E] [MetricSpace E] {R : ℝ}
    {g : Grid E I} {U : Set E} {q : E → ℝ} {p : E → ℝ × ℝ}

def candidates (p : E → ℝ × ℝ) (S : Finset I) (x : I → E) (j : I → ℕ) (w : Triple) :=
  ∃ i ∈ S, w = logs (p (x i)) (j i)

def Hitting (R : ℝ) (g : Grid E I) (U : Set E) (q : E → ℝ) (p : E → ℝ × ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∃ (B : ℝ) (P : ℕ), ∀ᶠ k : ℕ in atTop,
    ∀ a < blocks k, ∀ w ∈ U, ∀ (h : Arms), z h = mass (vec (p w)) → Patch h (floorMass R) →
    ∀ (S : Finset I) (x : I → E) (j : I → ℕ), radius k ^ (g.dim-1) ≤ S.card →
      (∀ i ∈ S, x i ∈ U ∧ dist (x i) w ≤ width k ∧
        g.code (1/M k) (x i) = i ∧ block k a (j i)) →
      ∃ Q : Triple, ∀ t ∈ Set.Icc (radius k) (2*radius k),
        Hit h k P (floorMass R) T B (candidates p S x j) (target Q t)
          (level S.card (q w) (radius k^(g.dim-1)))

theorem finish (hR : 1 ≤ R) (hU : ∀ x ∈ U, Zone R (p x))
    (hp : ∀ x y, dist (p x) (p y) ≤ dist x y)
    (e : Hitting R g U q p) : FiniteReturn.{u} g U q p := by
  intro K _ _ G
  let c := floorMass R
  have rp := zero_lt_one.trans_le hR
  have cp : 0 < c := by unfold c floorMass; positivity
  obtain ⟨C,T,hc⟩ := uniform.{u} c
  obtain ⟨B,P,hit⟩ := e T hc.2.1
  refine ⟨2*P+3,?_⟩
  filter_upwards [hit,large_fee hc.1 B R P,credit_range P,radius_large,
    poly_large.eventually (eventually_ge_atTop 2),width_small rp,
    poly_large.eventually (eventually_ge_atTop (40/c^3))] with k hk hf he hr hu hw hy
  intro a ha w wU L hL S x j hs ok
  obtain ⟨i,hi⟩ := hs
  obtain ⟨xi,_,_,hji,hci⟩ := ok i hi
  have hl := ((hU _ xi).lower G (scale_bounds ha hji).2.2).trans hci
  refine ⟨hl,?_⟩
  intro count
  obtain ⟨h,hz,_,patch⟩ := (hU _ wU).shape
  obtain ⟨Q,good⟩ := hk a ha w wU h hz patch S x j count
    (fun i hi => by obtain ⟨a,b,c,d,_⟩ := ok i hi;exact ⟨a,b,c,d⟩)
  have bd : 40/poly k ≤ c^3 := (div_le_iff₀' (poly_pos _)).mpr ((div_le_iff₀ (by positivity)).mp hy)
  refine ⟨h,G.point h,0,Q,_,credit_ge k,bd.trans patch.step.1,bd.trans patch.step.2,?_⟩
  intro t ht
  apply Stop.realize (G.li h) hl hc _ hu hr hf he (good t ht)
  intro X hX
  obtain ⟨i,hi,rfl⟩ := hX
  obtain ⟨xU,dx,_,ji,ci⟩ := ok i hi
  exact ⟨(hU _ xU).logs_pos (scale_bounds ha ji).2.2,
    cheap K (hU _ wU) hz (hU _ xU) ((hp _ _).trans dx) ha ji hw hL ci⟩

def LineHitting : Prop := ∀ n : ℕ, Hitting (n+2) line (strip n)
    (fun β => 2*max 1 β) (fun β => (1,β))

def PlaneHitting : Prop := ∀ n : ℕ, Hitting (n+2) plane (sheet n) (fun _ => 1) id

theorem line_zone {n : ℕ} {β : ℝ} (u : β ∈ strip n) : Zone (n+2) (1,β) := by
  have hi : 1/((n:ℝ)+2) ≤ 1/((n:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have ld : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  refine ⟨by linarith,?_,by norm_num;linarith,by linarith [u.2]⟩
  norm_num [margin]
  rw [one_div] at hi
  repeat' first | constructor | linarith [u.1,show 0 ≤ 1/((n:ℝ)+1) by positivity]

theorem line_count (h : LineHitting) : LineCount.{u} := by
  intro n
  apply local_count (A:=2*(n+2))
  · intro w hw
    push_cast
    constructor
    · linarith [le_max_left (1:ℝ) w]
    · have : max 1 w ≤ (n:ℝ)+2 := max_le (by linarith) (by linarith [hw.2])
      linarith
  exact finish (by linarith : 1 ≤ (n:ℝ)+2) (fun _ hu => line_zone hu)
    (by intro x y; simp [Prod.dist_eq,dist_nonneg]) (h n)

theorem plane_count (h : PlaneHitting) : PlaneCount.{u} := by
  intro n
  have large (w) (hw : w ∈ sheet n) : Zone (n+2) w :=
    ⟨by linarith,(one_div_le_one_div_of_le (by positivity) (by linarith)).trans hw.1,
      by linarith [hw.2.1],by linarith [hw.2.2]⟩
  apply local_count (A:=1) (fun _ _ => ⟨le_rfl,by norm_num⟩)
  exact finish (by linarith : 1 ≤ (n:ℝ)+2) (p:=id) large (fun _ _ => le_rfl) (h n)

end BorderRank.Exceptional.Stop
