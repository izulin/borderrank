import BorderRank.TripodFactors
import BorderRank.TripodStep

/-! Appendix G. The common factor contributed by the output batch
cancels from all successive price and dimension ratios. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Real Finset
universe u
variable {K : Type u} [Field K] {h : Arms} {n a b R : ℕ} {s : Contact K h}

theorem Weighted.scale {Q g v D : ℝ} {q w : Fin n → ℝ}
    (e : Weighted Q g q w) (pv : 0 < v) (pd : 0 ≤ D) :
    Weighted Q g (fun i => q i*v) (fun i => w i*D) := by
  intro i j le
  rw [mul_div_mul_right _ _ pv.ne',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (e i j le) pd

theorem share_aux [Infinite K] {X Y : Tensor K} (f : Factors s X Y R) (T : Fin n → Tensor K)
    (r : Fin n → ℕ) {Q : ℝ} (excess : center h f.V ≤ Q * s.f f.V)
    (pt : ∀ i, 0 < s.f (T i)) (cx : ∀ i, center h (T i) = s.f (T i))
    (target : ∀ i, Conv (r i) X R ((T i).prod Y))
    (sy : Weighted Q h.Y (fun i => s.f (T i))
      (fun i => (Fintype.card (T i).shape.Y : ℝ)^h.Y))
    (sz : Weighted Q h.Z (fun i => s.f (T i))
      (fun i => (Fintype.card (T i).shape.Z : ℝ)^h.Z)) :
    ∑ i, s.f (T i)*s.f f.V/(r i*s.f f.W) ≤ 4 := by
  let A i := (T i).prod f.V
  apply share s f.W A r (fun i => s.f (T i)*s.f f.V)
    (fun i => (Fintype.card (A i).shape.X:ℝ)^h.X)
    (fun i => (Fintype.card (A i).shape.Y:ℝ)^h.Y)
    (fun i => (Fintype.card (A i).shape.Z:ℝ)^h.Z)
    Q (fun i => f.lift (target i)) (fun i => (s.mul _ _).symm.le)
    (fun i => mul_pos (pt i) f.pv) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
  · intro i
    change center h ((T i).prod f.V) ≤ _
    rw [center_mul,cx]
    linarith only [mul_le_mul_of_nonneg_left excess (pt i).le]
  · have eq (i : Fin n) : Fintype.card (A i).shape.Y = _ :=
      Fintype.card_prod (T i).shape.Y f.V.shape.Y
    simp only [eq,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact sy.scale f.pv (by positivity)
  have eq (i : Fin n) : Fintype.card (A i).shape.Z = _ :=
    Fintype.card_prod (T i).shape.Z f.V.shape.Z
  simp only [eq,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact sz.scale f.pv (by positivity)

theorem width_batch [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i)
    {X Y : Tensor K} (px : 0 < s.f X) (py : 0 < s.f Y)
    (pa : 0 < a) (pb : 0 < b) (pR : 0 < R)
    (w r : Fin n → ℕ) (pw : ∀ i, 0 < w i)
    (target : ∀ i, Conv (r i) X R ((mm K a b (w i)).prod Y))
    (step : ∀ i j : Fin n, i.val = j.val+1 →
      log (w j:ℝ) ≤ log (w i:ℝ) ∧
      log 16 + (s.gap Y - 1 + labelFactor*(1+h.A*√(log R))) ≤
        (1-(h.Y+h.Z))*min h.Y h.Z*(log (w i:ℝ)-log (w j:ℝ))) :
    ∑ i, R*s.f (mm K a b (w i))*s.f Y/(r i*s.f X) ≤ 4*labelFactor := by
  obtain ⟨f⟩ := factors s li px py pR
  let u := s.gap Y - 1 + labelFactor*(1+h.A*√(log R))
  let T (i) := mm K a b (w i)
  have ex : center h f.V ≤ exp u * s.f f.V := by
    apply (div_le_iff₀ f.pv).mp
    apply (log_le_iff_le_exp (div_pos (f.pv.trans_le (s.bound f.V)) f.pv)).mp
    have t := f.bound
    rw [Contact.gap] at t
    unfold u
    linarith only [t]
  have g {e : ℝ} (he : min h.Y h.Z ≤ e) (i j : Fin n) (d : i.val = j.val+1) :
      log (w j:ℝ) ≤ log (w i:ℝ) ∧
      log (16*exp u) ≤ (1-(h.Y+h.Z))*e*(log (w i:ℝ)-log (w j:ℝ)) := by
    obtain ⟨a',b'⟩ := step i j d
    refine ⟨a',?_⟩
    rw [log_mul (by positivity) (by positivity),log_exp]
    have pos : 0 ≤ 1-(h.Y+h.Z) := sub_nonneg.mpr (Walk.opposite_le h 0)
    exact b'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he pos)
      (sub_nonneg.mpr a'))
  have packed := share_aux f T r ex (fun i => s.mm_pos pa pb (pw i))
    (fun i => s.mm_center pa pb (pw i)) target
    (by simpa [T,mm] using width_weight s pa pb pw (exp_pos u) b pb (g (min_le_left _ _)))
    (by simpa [T,mm] using width_weight s pa pb pw (exp_pos u) a pa (g (min_le_right _ _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right packed labelFactor_pos.le)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have pi : 0 < s.f (T i) := s.mm_pos pa pb (pw i)
  have pr : 0 < (r i:ℝ) := by
    have q := s.mono (f.lift (target i))
    rw [s.mul,s.copies] at q
    exact pos_of_mul_pos_left ((mul_pos pi f.pv).trans_le q) f.pw.le
  have fw := f.pw
  change R*s.f (T i)*s.f Y / (r i * s.f X) ≤ _
  field_simp
  linarith only [f.fee]

theorem packet_sum [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i)
    {C : Tensor K} (pc : 0 < s.f C) (exactC : s.gap C = 1)
    (pa : 0 < a) (pb : 0 < b) (pR : 0 < R)
    (w r : Fin n → ℕ) (pw : ∀ i, 0 < w i)
    (target : ∀ i, Conv (r i) C R ((mm K a b (w i)).prod C))
    (step : ∀ i j : Fin n, i.val = j.val+1 →
      log (w j:ℝ) ≤ log (w i:ℝ) ∧
      log 16 + labelFactor*(1+h.A*√(log R)) ≤
        (1-(h.Y+h.Z))*min h.Y h.Z*(log (w i:ℝ)-log (w j:ℝ)))
    : ∑ i, R*s.f (mm K a b (w i))/(r i:ℝ) ≤ 4*labelFactor := by
  have t := width_batch s li pc pc pa pb pR w r pw target
    (by simpa only [exactC,sub_self,zero_add] using step)
  simp_rw [mul_div_mul_right _ _ pc.ne'] at t
  exact t

theorem packets [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i)
    {C : Tensor K} (pc : 0 < s.f C) (exactC : s.gap C = 1)
    (pa : 0 < a) (pb : 0 < b) (pR : 0 < R)
    (w r : Fin n → ℕ) (pw : ∀ i, 0 < w i)
    (target : ∀ i, Conv (r i) C R ((mm K a b (w i)).prod C))
    (step : ∀ i j : Fin n, i.val = j.val+1 →
      log (w j:ℝ) ≤ log (w i:ℝ) ∧
      log 16 + labelFactor*(1+h.A*√(log R)) ≤
        (1-(h.Y+h.Z))*min h.Y h.Z*(log (w i:ℝ)-log (w j:ℝ)))
    {y : ℝ} (lower : ∀ i, y ≤ R*s.f (mm K a b (w i))/(r i:ℝ)) :
    (n:ℝ)*y ≤ 4*labelFactor := by
  have t := packet_sum s li pc exactC pa pb pR w r pw target step
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    using (sum_le_sum (s:=univ) (fun i _ => lower i)).trans t

end BorderRank.Tripod.Sharing
