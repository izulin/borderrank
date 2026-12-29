import BorderRank.TripodCappedTree

/-! Capped square estimate from finite steering. The common initial
matrix product enters each price as a multiplicative factor and
therefore cancels. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace BorderRank.Tripod.Capped
open Walk Real Finset Density
universe u
variable {K : Type u} [Field K] [Infinite K] {W V X Y : Tensor K} {a b J M : ℕ}
    {s : Contact K symmetric} {C d : ℝ} {m : ℕ → ℕ} {H : ℕ → ℝ}

namespace Grid
variable (g : Grid C d J M a H m)

include g
def source (W : Tensor K) := batch g.S ((wire K g.W).prod W)

def base := g.P * Walk.cost symmetric (dim g.W)

theorem base_pos : 0 < g.base := mul_pos g.pp (cost_pos symmetric (dim_pos g.pw))

theorem root (s : Contact K symmetric) (li : ∀ i,s.Li i) (pv : 0 < s.f V)
    (convert : ∀ i ∈ Ico J (J+M), batch (m i) W ⊵ (square K (2^i)).prod V)
    (r : Fin g.n) :
    ∃ T : Tensor K, g.source W ⊵ T ∧ T.shape = box (boxSize (g.B r) V) ∧
      g.base * s.f V/2 ≤ s.f T := by
  let D := (node K g.A g.W g.o).prod W
  have conv : g.source W ⊵ D := (Deg.unassoc _ _ _).trans
    (((poly_start K g.A g.o g.length).right (wire K g.W)).right W)
  obtain ⟨f,hf⟩ := s.phi_half D (boxSize (g.B r) V)
  refine ⟨D.image f,conv.map f,rfl,?_⟩
  have u := value s li pv convert (g.trees r) (g.pb r)
  have p := pv.trans_le (s.bound V)
  have q := cost_pos symmetric (g.pb r)
  rw [normalizedPhi,box_price,← mul_div_assoc,le_div_iff₀ (mul_pos q p),
    div_mul_eq_mul_div,div_le_iff₀ p] at u
  apply (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr
  apply le_trans _ hf
  apply le_of_mul_le_mul_right _ p
  unfold base
  linarith only [u,mul_le_mul_of_nonneg_right (g.yield r) (mul_pos pv p).le]

theorem scaled {z : ℝ} {v : ℕ} (_le : 0 ≤ z) {L : Fin g.n → ℕ}
    (p : Sharing.Spaced g.Q (fun i => (L i:ℝ)^z)) :
    Sharing.Spaced g.Q (fun i => (↑(L i * v):ℝ)^z) := by
  intro i j e
  dsimp only
  rw [Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p i j e) (by positivity)

theorem volume (s : Contact K symmetric) (li : ∀ i,s.Li i) (pv : 0 < s.f V)
    (cv : center symmetric V ≤ exp ((1+labelFactor)*d) * s.f V)
    (convert : ∀ i ∈ Ico J (J+M), batch (m i) W ⊵ (square K (2^i)).prod V) :
    (g.n:ℝ)*g.P*s.f V ≤ 4*g.S*s.f W := by
  choose T hT shape pay using g.root s li pv convert
  let U r := boxSize (g.B r) V
  have bd (r) : (U r 0:ℝ)^symmetric.X * (U r 1:ℝ)^symmetric.Y * (U r 2:ℝ)^symmetric.Z ≤
      g.Q * (g.base * s.f V/2) := by
    change Walk.cost symmetric (boxSize (g.B r) V) ≤ _
    rw [box_price]
    refine (mul_le_mul_of_nonneg_left cv (cost_pos symmetric (g.pb r)).le).trans ?_
    unfold base
    linarith only [mul_le_mul_of_nonneg_right (g.excess r) pv.le]
  have u := Sharing.equal s (g.source W) T (fun _ => g.base * s.f V/2)
    (fun r => (U r 0:ℝ)^symmetric.X) (fun r => (U r 1:ℝ)^symmetric.Y)
    (fun r => (U r 2:ℝ)^symmetric.Z) g.Q hT pay (fun _ => half_pos (mul_pos g.base_pos pv))
    (fun r => by rw [shape,show Fintype.card (box (U r)).X = U r 0 from Fintype.card_fin _]) (fun r => by rw [shape,show Fintype.card (box (U r)).Y = U r 1 from Fintype.card_fin _])
    (fun r => by rw [shape,show Fintype.card (box (U r)).Z = U r 2 from Fintype.card_fin _]) bd
    (g.scaled symmetric.Ypos.le g.growY) (g.scaled symmetric.Zpos.le g.growZ)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,source,s.copies,s.mul,
    ← wire_price s g.pw,base] at u
  apply le_of_mul_le_mul_right _ (cost_pos symmetric (dim_pos g.pw))
  linarith only [u]

theorem mass (pc : 0 ≤ C) (pd : 1 ≤ d) {x y η : ℝ}
    (py : 0 < y) (first : g.n*g.P*y ≤ 4*g.S*x)
    (second : a*x ≤ labelFactor*η*y) :
    (∑ i ∈ Ico J (J+M), 1 / H i^2) ≤
      C * (4*labelFactor)^2 * η^2 * ray 1 d M := by
  have u : (g.n:ℝ)*a*g.P ≤ g.S*(4*labelFactor)*η := by
    apply le_of_mul_le_mul_right _ py
    linarith only [mul_le_mul_of_nonneg_left first (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_left second (Nat.cast_nonneg g.S)]
  have pr : 0 ≤ ray 1 d M := by
    have dp : 0 < d := by linarith
    exact mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (by positivity)))
  have pp := g.pp
  have ps := g.ps
  apply le_of_mul_le_mul_right _ (show 0 < (g.S:ℝ)^2 by positivity)
  refine g.budget.trans ?_
  calc
    _ ≤ C * (g.S*(4*labelFactor)*η)^2 * ray 1 d M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) u 2) pc) pr
    _ = _ := by ring

end Grid

theorem capped (s : Contact K symmetric) (li : ∀ i,s.Li i) (pc : 0 ≤ C) (stop : Stopping C) :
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
  obtain ⟨g⟩ := stop (s.penalty Y b) J M a H m pd pj (by omega) pa
    (fun i hi => s.overhead_ge i _ (good i hi).1)
    (fun i hi => slots_small K (good i hi).1 (good i hi).2)
  have u := g.volume s li f.pv (f.center_slack py)
    (W:=f.W) (fun i hi => convert_slots f c (good i hi).1)
  exact g.mass pc pd f.pv u (f.gain px py pb a)

end BorderRank.Tripod.Capped
