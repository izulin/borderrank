import BorderRank.TripodStop

/-! A single compression for many target sizes. The auxiliary pair
depends on the batch size, the two external tensors and the placement,
but is independent of all the additional target factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Tripod
open Real Finset
universe u
variable {K : Type u} [Field K] {h : Arms} {a b : ℕ} {X Y : Tensor K}

structure Factors (s : Contact K h) (X Y : Tensor K) (b : ℕ) where
  W : Tensor K
  V : Tensor K
  pw : 0 < s.f W
  pv : 0 < s.f V
  lift : ∀ {l : ℕ} {T : Tensor K}, Conv l X b (T.prod Y) → batch l W ⊵ T.prod V
  fee : b * s.f W * s.f Y ≤ labelFactor * s.f V * s.f X
  bound : s.gap V ≤ s.gap Y + labelFactor * (1+h.A*√(log b)) - 1

theorem factors [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i)
    (px : 0 < s.f X) (py : 0 < s.f Y) (pb : 0 < b) : Nonempty (Factors s X Y b) := by
  obtain ⟨U,Z,pu,pz,c,q,g⟩ := labels s li b pb
  change 0 < s.f U at pu
  change 0 < s.f Z at pz
  change s.gap Z ≤ _ at g
  change (b:ℝ) * s.f U ≤ labelFactor * s.f Z at q
  refine ⟨⟨X.prod U,Y.prod Z,by rw [s.mul]; positivity,by rw [s.mul]; positivity,?_,?_,?_⟩⟩
  · intro l T d
    have e : Conv l (X.prod U) 1 ((T.prod Y).prod Z) := s.system.compress d c
    exact (show batch l (X.prod U) ⊵ _ from e).trans ((Deg.one _).trans (Deg.assoc _ _ _))
  · rw [s.mul,s.mul]
    linarith only [mul_le_mul_of_nonneg_right q (mul_pos px py).le]
  rw [s.gap_mul py pz]
  linarith only [g]

namespace Factors
variable {s : Contact K h} (f : Factors s X Y b)

theorem gain (_px : 0 < s.f X) (py : 0 < s.f Y) (pb : 0 < b) (a : ℕ) :
    a * s.f f.W ≤ labelFactor * (a * s.f X / (b * s.f Y)) * s.f f.V := by
  have c := mul_le_mul_of_nonneg_left f.fee (Nat.cast_nonneg a)
  field_simp
  linarith only [c]

theorem center_slack (py : 0 < s.f Y) :
    center h f.V ≤ exp ((1+labelFactor)*(s.gap Y + h.A*√(log b))) * s.f f.V := by
  apply (div_le_iff₀ f.pv).mp
  have pc := f.pv.trans_le (s.bound f.V)
  apply (log_le_iff_le_exp (div_pos pc f.pv)).mp
  have v := f.bound
  rw [Contact.gap] at v
  linarith only [v,mul_le_mul_of_nonneg_left (s.gap_ge py) labelFactor_pos.le,
    mul_nonneg h.Apos.le (sqrt_nonneg (log b))]

end Factors

namespace Capped

def slots (K : Type u) [Field K] (a i q : ℕ) :=
  cost K i q * ⌈(a:ℝ)/q⌉₊

theorem slots_small (K : Type u) [Field K] {i q : ℕ} (pq : 1 ≤ q) (qa : q ≤ a) :
    (slots K a i q:ℝ) ≤ 2*a*exp (rate*i)*overhead K i q := by
  have p : 0 < (q:ℝ) := by positivity
  have le : 1 ≤ (a:ℝ)/q := (one_le_div p).mpr (by exact_mod_cast qa)
  have e := Nat.ceil_lt_add_one (show 0 ≤ (a:ℝ)/q by positivity)
  unfold slots overhead
  rw [Nat.cast_mul]
  calc
    _ ≤ (cost K i q:ℝ)*(2*((a:ℝ)/q)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

theorem repeat_rank {i q : ℕ} (pq : 1 ≤ q) :
    unitTensor K (slots K a i q) ⊵ batch a (square K (2^i)) := by
  let l := ⌈(a:ℝ)/q⌉₊
  have p : (a:ℝ) ≤ (l:ℝ) * q := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have le : a ≤ q*l := by rw [Nat.mul_comm]; exact_mod_cast p
  let T := square K (2^i)
  have d : Conv (slots K a i q) (unitTensor K 1) (q*l) T := (conv_br T q).scale l
  exact (Deg.unone _).trans
    ((Deg.swap _ _).trans ((show batch _ _ ⊵ _ from d).trans ((unitTensor.mono K le).right T)))

theorem convert_slots {s : Contact K symmetric} (f : Factors s X Y b) (c : Conv a X b Y)
    {i q : ℕ} (pq : 1 ≤ q) :
    batch (slots K a i q) f.W ⊵ (square K (2^i)).prod f.V := by
  apply f.lift
  exact ((repeat_rank (a:=a) (i:=i) pq).right X).trans ((Deg.assoc _ _ _).trans (c.left _))

end Capped
end BorderRank.Tripod
