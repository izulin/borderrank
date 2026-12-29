import BorderRank.TrackingRoot

/-! Rounded products for a complete grid of output widths and the
matching auxiliary factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tracking.Region
open Real Steering Steering.GoodPath.Shape Tripod Tripod.Sharing
open scoped Classical
universe u
variable {F : Type u} [Field F] {α Q : ℝ} {M d J : ℕ} {b : ℕ → ℕ}
    (w : Region F α M d J b) {t : ℤ}

def length := ⌈exp (w.source 1)⌉₊
def outWidth (t : ℤ) := ⌈exp (w.shifted t 0 - allowance w.a.k)⌉₊
def extra (t : ℤ) (i : Fin w.a.count) :=
  need w.a.k (w.missing (w.a.count-1-i.val) t)
def batches (i : Fin w.a.count) := b (J+1+i.val)

theorem quote (ht : t ∈ w.band) :
    exp (w.pool t-10^18) ≤ w.contact.f (mm F w.length w.length (w.outWidth t)) := by
  let v := w.shifted t - allowance w.a.k • Move.unit 0
  obtain ⟨h,g,_⟩ := w.wire_value ht
  have e : v 0 ≤ log (w.outWidth t) := by
    simpa [v,Move.unit,outWidth] using (grid_log h).1
  have e₁ : v 1 ≤ log w.length := by
    simpa [v,Move.unit,shifted,length] using (grid_log g).1
  have e₂ : v 2 ≤ log w.length := by
    simpa [v,Move.unit,shifted,length,w.long_wire] using (grid_log g).1
  apply le_trans _ (symmetric_quote _ (w.a.block.at_most_one w.lo w.hi)
    w.contact (Nat.ceil_pos.mpr (exp_pos _)) (Nat.ceil_pos.mpr (exp_pos _)) e e₁ e₂)
  rw [exp_le_exp]
  change w.pool t - _ ≤ dot (prices w.dir.z) v
  rw [dot_sub,dot_smul,pool,allowance]
  have u : dot (prices w.dir.z) (Move.unit 0) = prices w.dir.z 0 := by simp [dot,Move.unit]
  rw [u]
  linarith only [w.cheap]

theorem invoice (ht : t ∈ w.band) :
    Invoice w.terrain t M (w.pool t)
      (orders F α (J+1) w.batches (catalyst M) (w.extra t)) := by
  constructor
  · intro i hi _
    have u : i < w.a.count := hi
    let k : Fin w.a.count := ⟨w.a.count-1-i,by omega⟩
    have e : J+1+k.val = w.idx i := by unfold idx k;dsimp;omega
    have r : w.a.count-1-k.val = i := by unfold k;dsimp;omega
    refine ⟨k,w.missing i t,w.coordinates i t,?_,?_,?_⟩
    · unfold orders extra cargo
      simp only [r]
      rfl
    · change 0 ≤ priceWeight F α (J+1) w.batches k
      unfold priceWeight
      positivity
    change plain F α w.dir (w.idx i) (b (w.idx i)) =
      priceWeight F α (J+1) w.batches k*exp (w.pool t-dot (prices w.dir.z) (w.missing i t))
    rw [priceWeight,batches,e,pool,missing,dot_sub,sub_sub_cancel]
    rfl
  intro i hi
  change w.time i + prices w.dir.z 0*(1*t) ≤ _
  rw [one_mul]
  exact w.duration ht hi

theorem fit (t : ℤ) (i : Fin w.a.count) :
    w.length ≤ 2^(J+1+i.val)*w.extra t i 1 ∧
    w.length ≤ 2^(J+1+i.val)*w.extra t i 2 ∧
    w.outWidth t ≤ width α (2^(J+1+i.val))*w.extra t i 0 := by
  let j := J+1+i.val
  have e : w.idx (w.a.count-1-i.val) = j := by unfold idx j;omega
  have h := site_dims α (show 1 ≤ j by unfold j;omega)
  have t' (l : Fin 3) :
      ⌈exp (reduceWidth w.a.k (w.shifted t) l)⌉₊ ≤
        (if l=0 then width α (2^j) else 2^j)*w.extra t i l := by
    have hl : exp (site α j l) ≤ ↑(if l=0 then width α (2^j) else 2^j:ℕ) := by
      fin_cases l
      · exact h.1
      · exact h.2.1.le
      exact h.2.2.le
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    unfold extra need
    refine le_trans ?_ (mul_le_mul hl (Nat.le_ceil _) (exp_pos _).le (Nat.cast_nonneg _))
    rw [← exp_add,exp_le_exp,missing,e,reduceWidth,reduceWidth,Pi.sub_apply]
    linarith
  exact ⟨by simpa [reduceWidth,length,shifted,Move.unit,j] using t' 1,
    by simpa [reduceWidth,length,shifted,Move.unit,j,w.long_wire] using t' 2,
    by simpa [reduceWidth,outWidth,j] using t' 0⟩

theorem issue [Infinite F] (ht : t ∈ w.band)
    (big : (d:ℝ) ≤ w.a.k) (hp : 1 ≤ Q) (thin : Frame.Shape.Thin F Q (1/2))
    (hD : finalCost Q d ≤ M) (hc : CheapStart M (2*d) (finalCost Q d)) :
    Adds w.contact α (J+1) w.batches (square F (catalyst M))
      (mm F w.length w.length (w.outWidth t))
      (yieldAt w.terrain M d (finalCost Q d) t) := by
  have le := w.a.fewer.le.trans w.a.block.span_le
  obtain ⟨r⟩ := dispatch w.a.tape le w.a.time (w.a.block.arms w.lo)
    (w.a.block.at_most_one w.lo w.hi) rfl w.within big hp thin hD hc (w.invoice ht)
    (w.fit t) (w.wire_value ht).2.2 (w.quote ht)
  exact r.issue _

end BorderRank.Tracking.Region
