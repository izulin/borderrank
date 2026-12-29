import BorderRank.TrackingSimulate

/-! Completion at scale k squared. Reducing the requested width by
a fixed multiple of k has bounded price and puts the residual on the
thin side of its own threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {γ k : ℝ} {v : Triple}

def allowance (k : ℝ) := 10^16*k

theorem final_long (p : 1/2 < γ) (q : γ ≤ 1)
    (hk : 10^40 ≤ k) (pc : prices (direction p q).z 0 * k ≤ 8)
    (hw : |offset (direction p q) v| ≤ 2*10^12*k)
    (low : k^2/2 ≤ dot (prices (direction p q).z) v)
    (high : dot (prices (direction p q).z) v ≤ 17*k^2) :
    k^2/4 ≤ v 1+v 2 ∧ v 1+v 2 ≤ 20*k^2 ∧
    v 1+v 2 ≤ dot (prices (direction p q).z) v + 2*10^13 := by
  let S := v 1 + v 2
  let o := offset (direction p q) v
  let P := prices (direction p q).z 0
  let T := dot (prices (direction p q).z) v
  have pp : 0 < γ := by linarith
  have po : |P*o| ≤ 2*10^13 := by
    rw [abs_mul,abs_of_nonneg ((direction p q).price_nonneg 0)]
    unfold o
    linarith only [pc,mul_le_mul_of_nonneg_left hw ((direction p q).price_nonneg 0)]
  have f : T = omega γ/2*S + P*o := by
    unfold T P S o
    rw [direction_price,(orientation p q _).2,short_price,omega]
    field_simp
    ring
  have a : 1 ≤ omega γ/2 := by
    unfold omega
    linarith only [div_nonneg (sq_nonneg (γ-1/2)) pp.le]
  have b : omega γ/2 ≤ 3/2 := by
    have r : (γ-1/2)^2/γ ≤ 1 := (div_le_iff₀ pp).mpr (by nlinarith)
    unfold omega;linarith
  have h : 10^40 ≤ k^2 := hk.trans (le_self_pow₀ (by linarith) (by decide))
  change k^2/2 ≤ T at low
  change T ≤ 17*k^2 at high
  have hs : 0 ≤ S := nonneg_of_mul_nonneg_right
    (show 0 ≤ omega γ/2*S by linarith [abs_le.mp po]) (by linarith)
  change k^2/4 ≤ S ∧ S ≤ 20*k^2 ∧ S ≤ T + _
  have h₁ := mul_le_mul_of_nonneg_right a hs
  have h₂ := mul_le_mul_of_nonneg_right b hs
  constructor
  · linarith [abs_le.mp po]
  constructor <;> linarith [abs_le.mp po]

theorem final_short {x y z : ℝ} (p : 1/2 < γ)
    (hi : (γ-1/2)*k ≤ 2) (hk : 10^40 ≤ k)
    (hw : |z-γ*((x+y)/2)| ≤ 2*10^12*k)
    (he : |y-x| ≤ 10^10*k)
    (low : k^2/4 ≤ x+y) (high : x+y ≤ 20*k^2) :
    0 < x ∧ 0 < y ∧ 0 ≤ z-allowance k ∧ (1/2)^2*y ≤ x ∧
      (1/2)^2*x ≤ y ∧ z-allowance k ≤ x*y/(x+y) := by
  have pk : 0 < k := by linarith
  have s : (10:ℝ)^40*k ≤ k^2 := by linarith only [mul_le_mul_of_nonneg_right hk pk.le]
  have ps : 0 < x+y := by linarith
  have a := mul_le_mul_of_nonneg_right p.le ps.le
  have b := mul_le_mul_of_nonneg_left high (sub_nonneg.mpr p.le)
  have c := mul_le_mul_of_nonneg_right hi pk.le
  have m : z-γ*((x+y)/2) ≤ 2*10^12*k := (abs_le.mp hw).2
  unfold allowance
  refine ⟨by linarith [abs_le.mp he],by linarith [abs_le.mp he],by linarith [abs_le.mp hw],
    by linarith [abs_le.mp he],by linarith [abs_le.mp he],?_⟩
  rw [le_div_iff₀ ps]
  have t : z-10^16*k ≤ (x+y)/4 - 10^14*k := by linarith
  have e := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at e
  have u := mul_le_mul_of_nonneg_left low pk.le
  have u' := mul_le_mul_of_nonneg_right hk (sq_nonneg k)
  linarith only [e,u,u',mul_le_mul_of_nonneg_right t ps.le,sq_nonneg k]

theorem final_shape (p : 1/2 < γ) (q : γ ≤ 1)
    (hk : 10^40 ≤ k) (pc : prices (direction p q).z 0 * k ≤ 8)
    (hi : (γ-1/2)*k ≤ 2)
    (hw : |offset (direction p q) v| ≤ 2*10^12*k)
    (hm : |imbalance (direction p q) v| ≤ 10^9*k)
    (low : k^2/2 ≤ dot (prices (direction p q).z) v)
    (high : dot (prices (direction p q).z) v ≤ 17*k^2) :
    0 < v 1 ∧ 0 < v 2 ∧ 0 ≤ v 0-allowance k ∧ (1/2)^2*v 2 ≤ v 1 ∧
      (1/2)^2*v 1 ≤ v 2 ∧ v 0-allowance k ≤ v 1*v 2/(v 1+v 2) ∧
      v 1+v 2 ≤ dot (prices (direction p q).z) v + 2*10^13 := by
  obtain ⟨l,h,c⟩ := final_long p q hk pc hw low high
  rw [(orientation p q v).1,abs_div,abs_mul,abs_of_pos (by linarith : 0 < 1+2*γ)] at hm
  norm_num at hm
  have he : |v 2-v 1| ≤ 10^10*k := by
    linarith only [hk,hm,mul_le_mul_of_nonneg_left p.le (abs_nonneg (v 2-v 1)),
      abs_nonneg (v 2-v 1)]
  rw [(orientation p q v).2] at hw
  obtain ⟨a,b,d,e,f,t⟩ := final_short p hi hk hw he l h
  exact ⟨a,b,d,e,f,t,c⟩

end BorderRank.Tracking
