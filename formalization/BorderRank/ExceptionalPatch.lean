import BorderRank.ExceptionalCompletion

/-! # Arm bounds on a closed patch of exponents -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Real Steering
universe u
variable {h : Arms} {c R : ℝ} {p : ℝ × ℝ}

theorem opposite_eq (h : Arms) : prices (z h) 0 = h.Y+h.Z ∧
    prices (z h) 1 = h.X+h.Z ∧ prices (z h) 2 = h.X+h.Y := by
  have aux (x y a b f : ℝ) (ha : a < 1) (hb : b < 1) (h₁ : x*a=h.A)
      (h₂ : y*b=h.A) (h₃ : f+a+b=1) (h₄ : (1+h.A-x-y)*f=h.A) :
      (1-2*((1-f)/2))/(4*((1-a)/2)*((1-b)/2)) = x+y := by
    rw [div_eq_iff (by have := sub_pos.mpr ha;have := sub_pos.mpr hb;positivity)]
    linear_combination h₄ + (x+y-h.A)*h₃ - b*h₁ - a*h₂
  norm_num [prices,side,z,rho,Fin.add_def]
  constructor
  · exact aux _ _ _ _ _ h.ult h.vlt (by rw [mul_comm,h.uY]) (by rw [mul_comm,h.vZ]) h.sum
      (by rw [← h.length];linear_combination h.tX)
  constructor
  · have he := aux _ _ _ _ _ h.vlt h.tlt (by rw [mul_comm,h.vZ]) (by rw [mul_comm,h.tX])
      (show h.u+h.v+h.t=1 by linarith [h.sum]) (by rw [← h.length];linear_combination h.uY)
    rwa [add_comm h.Z h.X] at he
  exact aux _ _ _ _ _ h.tlt h.ult (by rw [mul_comm,h.tX]) (by rw [mul_comm,h.uY])
    (by linarith [h.sum]) (by rw [← h.length];linear_combination h.vZ)

theorem rate_eq (h : Arms) (x : Triple) : rate h x = dot (prices (z h)) x := by
  obtain ⟨a,b,c⟩ := opposite_eq h
  norm_num [dot,a,b,c,rate,Walk.price,legs]
  ring

structure Patch (h : Arms) (c : ℝ) : Prop where
  pos : 0 < c
  small : c ≤ 1/8
  low : ∀ i, 4*c ≤ z h i
  high : ∀ i, z h i ≤ 1/2-c

theorem Patch.step (f : Patch h c) :
    c^3 ≤ h.Y*(1-(h.Y+h.Z)) ∧ c^3 ≤ h.Z*(1-(h.Y+h.Z)) := by
  have he := f.high
  have lo := f.low 0
  simp only [z] at he lo
  have h₁ : 2*c ≤ h.t := by simpa only [rho,ite_true] using (show 2*c ≤ rho h 0 by linarith [he 0])
  have h₂ : 2*c ≤ h.u := by
    have a := he 1
    norm_num [rho] at a
    linarith
  have h₃ : 2*c ≤ h.v := by
    have a := he 2
    norm_num [rho] at a
    linarith
  have cp := f.pos
  have hA : c/2 ≤ h.A := by
    linarith only [mul_le_mul_of_nonneg_right h₁ h.Xpos.le,mul_le_mul_of_nonneg_right h₂ h.Ypos.le,
      mul_le_mul_of_nonneg_right h₃ h.Zpos.le,mul_le_mul_of_nonneg_left h.length.ge cp.le,
      h.tX,h.uY,h.vZ,cp,mul_pos cp h.Apos]
  have hy : c/2 ≤ h.Y := hA.trans ((div_lt_one h.Ypos).mp h.ult).le
  have hz : c/2 ≤ h.Z := hA.trans ((div_lt_one h.Zpos).mp h.vlt).le
  have hx : c/2 ≤ h.X := hA.trans ((div_lt_one h.Xpos).mp h.tlt).le
  have hp : 2*c^2 ≤ 1-(h.Y+h.Z) := by
    have b₀ : 8*c ≤ 1-h.t := by norm_num [rho] at lo; linarith
    have b := mul_le_mul b₀ hx (by positivity) (by linarith)
    linarith only [b,h.length,h.tX,sq_nonneg c]
  constructor <;> linarith only [mul_le_mul hy hp (by positivity) h.Ypos.le,
    mul_le_mul hz hp (by positivity) h.Zpos.le]

def vec (p : ℝ × ℝ) : Triple := fun i => if i=0 then p.2 else if i=1 then 1 else p.1

def Zone (R : ℝ) (p : ℝ × ℝ) : Prop :=
  1 ≤ R ∧ 1/R ≤ margin p ∧ p.1 ≤ R ∧ p.2 ≤ R

def floorMass (R : ℝ) := 1/(100*R^4)

theorem Zone.pos (f : Zone R p) : 0 < R := zero_lt_one.trans_le f.1

theorem Zone.bounds (f : Zone R p) (i : Leg) : 1/R ≤ vec p i ∧ vec p i ≤ R := by
  have b := le_min_iff.mp (le_min_iff.mp f.2.1).1
  rcases leg_cases i with rfl|rfl|rfl
  · exact ⟨b.2,f.2.2.2⟩
  · exact ⟨(div_le_one f.pos).mpr f.1,f.1⟩
  exact ⟨b.1,f.2.2.1⟩

theorem Zone.vector (f : Zone R p) : Pos (vec p) :=
  fun i => lt_of_lt_of_le (div_pos one_pos f.pos) (f.bounds i).1

theorem Zone.shape (f : Zone R p) : ∃ h : Arms, z h = mass (vec p) ∧
    rate h (vec p) = W (vec p) ∧ Patch h (floorMass R) := by
  have hp := f.pos
  have hm : 0 < floorMass R := by unfold floorMass;positivity
  have h₁ := f.1
  have p₁ (i) := f.bounds i
  have m : floorMass R ≤ 1/8 := by
    unfold floorMass
    field_simp
    linarith [one_le_pow₀ (n:=4) h₁]
  have u (i) : pairs (vec p) i ≤ R^2 := by
    rw [sq]
    exact mul_le_mul (p₁ _).2 (p₁ _).2 (f.vector _).le hp.le
  have b : totalPair (vec p) ≤ 3*R^2 := by
    rw [← pairs_sum]
    linarith [u 0,u 1,u 2]
  have e : (4*floorMass R) * totalPair (vec p) ≤ (1/R)*(1/R) := by
    apply le_trans (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4*floorMass R))
    unfold floorMass
    field_simp
    norm_num
  have l (i) : 4*floorMass R ≤ mass (vec p) i :=
    (le_div_iff₀ f.vector.total).mpr (e.trans
      (mul_le_mul (p₁ _).1 (p₁ _).1 (by positivity) (f.vector _).le))
  have slack (i) : 1/R ≤ totalPair (vec p)-2*pairs (vec p) i := by
    obtain ⟨a,bc⟩ := le_min_iff.mp (le_min_iff.mp f.2.1).2
    obtain ⟨d,g⟩ := le_min_iff.mp bc
    rcases leg_cases i with rfl|rfl|rfl <;>
      norm_num [vec,totalPair,pairs,Fin.add_def] <;> rw [← one_div] <;> linarith
  have hmax (i) : mass (vec p) i ≤ 1/2-floorMass R := by
    have hl : 1/R ≤ 1 := (div_le_one hp).mpr h₁
    apply (div_le_iff₀ f.vector.total).mpr
    linarith only [slack i,e,mul_le_of_le_one_right (show 0 ≤ 1/R by positivity) hl,
      show 0 < 1/R by positivity]
  obtain ⟨h,hm',hw⟩ := contact f.vector (fun i => by linarith [hmax i])
  exact ⟨h,hm',hw,hm,m,by rw [hm'];exact l,by rw [hm'];exact hmax⟩

end BorderRank.Exceptional.Stop
