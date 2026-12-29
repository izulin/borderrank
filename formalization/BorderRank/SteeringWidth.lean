import BorderRank.SteeringTree
import BorderRank.Steering

/-!
Accounting for sector lengths. Every sector returns at least
(1−3/P)de disjoint translations. Rounding the initial and final
wire lengths costs at most another 2/P in relative terms.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering

universe u
variable {G H K P V U : ℕ}

namespace Wedge
variable (f : Wedge)
def spacing (K H : ℕ) := (K+H)/(f.d*f.e)+1
def channels (K H : ℕ) := (f.origin K+f.room K)/f.spacing K H + 1

theorem pos_area : 0 < f.d*f.e := Nat.mul_pos f.hd f.he

theorem spacing_lower (K H : ℕ) : K+H ≤ f.d*f.e*f.spacing K H :=
  (Nat.lt_mul_div_succ _ f.pos_area).le

theorem spacing_upper (K H : ℕ) : f.d*f.e*f.spacing K H ≤ K+H+f.d*f.e := by
  unfold spacing
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

theorem channels_fit (K H : ℕ) :
    (f.channels K H - 1)*f.spacing K H ≤ f.origin K + f.room K := by
  unfold channels
  rw [Nat.add_sub_cancel]
  exact Nat.div_mul_le_self _ _

theorem channels_cover (K H : ℕ) :
    f.origin K + f.room K ≤ f.spacing K H * f.channels K H := by
  exact (Nat.lt_mul_div_succ _ (show 0 < f.spacing K H from Nat.succ_pos _)).le

theorem interval_room (K : ℕ) :
    f.d*f.e*K ≤ f.d*f.e*(f.origin K+f.room K)+K+2*(f.d*f.e) := by
  have h₁ := Nat.lt_mul_div_succ (f.p*K) f.hd
  have h₂ := Nat.lt_mul_div_succ ((f.e-f.q)*K) f.he
  change f.p*K < f.d*(f.origin K+1) at h₁
  change (f.e-f.q)*K < f.e*(f.room K+1) at h₂
  rw [Nat.sub_mul] at h₂
  have ha : f.e*K ≤ f.e*(f.room K+1)+f.q*K := by omega
  calc
    _ = f.d*(f.e*K) := by ring
    _ ≤ f.d*(f.e*(f.room K+1)+f.q*K) := Nat.mul_le_mul_left _ ha
    _ = f.d*f.e*(f.room K+1)+f.e*(f.p*K)+K := by
      rw [Nat.mul_add,← Nat.mul_assoc f.d f.q,f.det]; ring
    _ ≤ f.d*f.e*(f.room K+1)+f.e*(f.d*(f.origin K+1))+K := by
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₁.le) _) _
    _ = _ := by ring

theorem many_channels (hp : 10 ≤ P) (hlo : P ≤ f.d*f.e)
    (hk : P*(H+f.d*f.e) ≤ K) :
    f.d*f.e*(P-3) ≤ f.channels K H * P := by
  let A := f.d*f.e
  let W := f.channels K H
  let L := f.spacing K H
  have hk' : P*(H+A) ≤ K := hk
  have hP : 2*P ≤ K := (Nat.mul_comm 2 P).le.trans
    ((Nat.mul_le_mul_left _ (show 2 ≤ H+A by unfold A; omega)).trans hk')
  have h₁ : A*K ≤ A*L*W + K + 2*A := by
    apply (f.interval_room K).trans
    rw [Nat.mul_assoc A L W]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left A (f.channels_cover K H)) K) _
  have h₂ : P*(A*L) ≤ (P+1)*K := by
    have h₃ := Nat.mul_le_mul_left P (f.spacing_upper K H)
    change P*(A*L) ≤ P*(K+H+A) at h₃
    nlinarith only [h₃,hk']
  have h₄ : P*(A*K) ≤ (P+1)*K*W + A*K + A*K := by
    apply (Nat.mul_le_mul_left P h₁).trans
    rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc]
    have h₅ : P*K ≤ A*K := Nat.mul_le_mul_right K hlo
    have h₆ : P*(2*A) ≤ A*K := by
      rw [show P*(2*A) = A*(2*P) by ring]
      exact Nat.mul_le_mul_left A hP
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h₂) h₅) h₆
  have h₅ : A*(P-2) ≤ W*(P+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < K by omega)
    rw [Nat.mul_sub A,Nat.mul_sub K]
    rw [Nat.sub_le_iff_le_add]
    nlinarith only [h₄]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P+1 by omega)
  change (P+1)*(A*(P-3)) ≤ (P+1)*(W*P)
  calc
    _ = A*((P-3)*(P+1)) := by ring
    _ ≤ A*((P-2)*P) := by
      apply Nat.mul_le_mul_left
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_add]
      omega
    _ = A*(P-2)*P := by ring
    _ ≤ W*(P+1)*P := Nat.mul_le_mul_right _ h₅
    _ = _ := by ring

def allocation (B : ℝ) := ⌊B * Farey.mass f⌋₊

theorem mass_pos : 0 < Farey.mass f := by
  unfold Farey.mass
  have := f.hd
  have := f.he
  positivity

theorem allocation_le {B : ℝ} (hb : 0 ≤ B) :
    (f.allocation B : ℝ) ≤ B * Farey.mass f :=
  Nat.floor_le (mul_nonneg hb f.mass_pos.le)

end Wedge

def wire (P : ℕ) (B : ℝ) := ⌊(1-4/(P:ℝ))*B⌋₊

theorem wire_lower {B : ℝ} (hp : 10 ≤ P) (hb : (P:ℝ) ≤ B) :
    (1-5/(P:ℝ))*B ≤ (wire P B : ℝ) := by
  have hP : 0 < (P:ℝ) := by exact_mod_cast (by omega : 0 < P)
  have h : 1 ≤ B/(P:ℝ) := (one_le_div hP).mpr hb
  have h' := Nat.lt_floor_add_one ((1-4/(P:ℝ))*B)
  unfold wire
  rw [show (1-5/(P:ℝ))*B=(1-4/(P:ℝ))*B-B/P by ring]
  linarith

theorem Wedge.enough (f : Wedge) {B : ℝ} (hp : 10 ≤ P) (hlo : P ≤ f.d*f.e)
    (hk : P*(H+f.d*f.e) ≤ K) (hb : (P:ℝ)*(f.d*f.e:ℝ) ≤ B) :
    wire P B ≤ f.allocation B * f.channels K H := by
  let A : ℝ := f.d*f.e
  have hp' : 10 ≤ (P:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (P:ℝ) := by linarith
  have ha : (P:ℝ) ≤ A := by unfold A; exact_mod_cast hlo
  have ha0 : 0 < A := by linarith
  have hb0 : 0 ≤ B := (mul_nonneg hp0.le ha0.le).trans hb
  have hs : 0 ≤ 1 - 4/(P:ℝ) := sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith))
  have hwa : B ≤ ((f.allocation B : ℝ) + 1)*A := by
    rw [← div_le_iff₀ ha0]
    unfold allocation
    rw [Farey.mass,mul_one_div]
    exact (Nat.lt_floor_add_one _).le
  have hw : B ≤ (f.allocation B : ℝ)*A + B/P := by
    have : A ≤ B/P := by
      apply (le_div_iff₀ hp0).mpr
      rw [mul_comm]; exact hb
    linarith
  have hc : A*((P:ℝ)-3) ≤ f.channels K H * (P:ℝ) := by
    have h := f.many_channels hp hlo hk
    have h' : ((f.d*f.e*(P-3):ℕ):ℝ) ≤ ((f.channels K H*P:ℕ):ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 3 ≤ P),Nat.cast_ofNat,
        Nat.cast_mul] at h'
    exact h'
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  apply (Nat.floor_le (mul_nonneg hs hb0)).trans
  apply le_of_mul_le_mul_right _ hp0
  have hc' := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (f.allocation B))
  have hw' := mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ (P:ℝ)-3)
  have hdiv : B/(P:ℝ) * P = B := div_mul_cancel₀ _ hp0.ne'
  have hdiv' : (4/(P:ℝ))*P = 4 := div_mul_cancel₀ _ hp0.ne'
  linarith only [hw',hc',hdiv,congrArg (· * B) hdiv',div_nonneg hb0 hp0.le]

end BorderRank.Steering
