import BorderRank.TrackingThin

/-! Turning the terminal logarithmic inequalities into integer
dimensions, using the threshold construction on the residual. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {γ P Q : ℝ} {v W : Triple} {D d i n : ℕ} {s : Terrain} {x : Position} {t : ℤ}
    {F : Type u} [Field F]

def reduceWidth (k : ℝ) (W : Triple) (i : Fin 3) :=
  W i - if i=0 then allowance k else 0
def need (k : ℝ) (W : Triple) : Sizes := fun i => ⌈exp (reduceWidth k W i)⌉₊
def catalyst (D : ℕ) := reserve D * readers D
def cargo (k : ℝ) (W : Triple) (D : ℕ) : Sizes := fun i => need k W i * catalyst D

structure Residual (s : Terrain) (i : ℕ) (t : ℤ) (W : Triple) : Prop where
  amount : dot (prices s.g.z) W = s.fee i + s.p*s.toll t
  short : offset s.g W = s.width i + s.toll t
  long : imbalance s.g W = 0

theorem Terrain.Finish.complete (h : s.Finish d t i n x) (hs : Residual s i t W)
    (p : 1/2 < γ) (q : γ ≤ 1) (eq : s.g = direction p q)
    (hi : (γ-1/2)*s.k ≤ 2) (big : (d:ℝ) ≤ s.k)
    (hp : 1 ≤ Q) (thin : Frame.Shape.Thin F Q (1/2)) :
    ∃ r : ℕ, 0 < r ∧
      (r:ℝ) ≤ 2*Q*exp (s.due i n (s.toll t) + (d*10^12+2*10^13)) ∧
      (∀ j, 0 ≤ reduceWidth s.k (W-x.gain) j) ∧
      ThinMatmul.Border.Ranked r (target F (need s.k (W-x.gain))) := by
  let v := W - x.gain
  have w : |offset s.g v| ≤ 2*10^12*s.k := by
    have e := h.test
    unfold Terrain.detects Terrain.center Terrain.short at e
    rw [off_sub,hs.short]
    unfold Terrain.toll
    convert e using 2
    ring
  have y : |imbalance s.g v| ≤ 10^9*s.k := by
    rw [imb_sub,hs.long,zero_sub,abs_neg]
    exact h.ratio
  have e : |dot (prices s.g.z) v - s.due i n (s.toll t)| ≤ d*10^12 := by
    rw [dot_sub,hs.amount,due,show ∀ a b c : ℝ, a-b-(a-c) = -(b-c) by intros;ring,abs_neg]
    exact h.price
  have a : 10^40*(s.k:ℝ) ≤ (s.k:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right s.kBig s.kpos.le]
  have a₀ : (s.k:ℝ)^2/2 ≤ dot (prices s.g.z) v := by
    linarith only [a,h.low,abs_le.mp e,s.kpos,big]
  have a₁ : dot (prices s.g.z) v ≤ 17*(s.k:ℝ)^2 := by
    linarith only [a,h.high,abs_le.mp e,s.kpos,big]
  have c := s.cheap
  rw [eq] at w y a₀ a₁ c
  obtain ⟨b,b',j,l,m,z,u⟩ := final_shape p q s.kBig c hi w y a₀ a₁
  rw [← eq] at u
  obtain ⟨r,le,rank⟩ := thin _ _ _ b b' j l m z
  refine ⟨r+1,by omega,?_,?_,by simpa [target,need,reduceWidth,v] using rank.mono (Nat.le_succ r)⟩
  · have f : 1 ≤ Q*exp (v 1+v 2) :=
      one_le_mul_of_one_le_of_one_le hp (one_le_exp_iff.mpr (by linarith))
    have e' := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (show v 1+v 2 ≤ s.due i n (s.toll t) + (d*10^12+2*10^13)
        by linarith [abs_le.mp e])) (zero_le_one.trans hp)
    push_cast
    linarith only [f,le,e']
  intro k
  change 0 ≤ reduceWidth s.k v k
  fin_cases k
  · exact j
  · simpa [reduceWidth] using b.le
  simpa [reduceWidth] using b'.le

theorem Tape.loaded {A : Arena} {m : ℕ} {k : ℝ} (p : Tape A D)
    (hm : m ≤ A.L*A.r) (hx : Valid D m x)
    (hw : ∀ j, 0 ≤ reduceWidth k (W-x.gain) j) (j : Fin 3) :
    height D m * cargo k W D j ≤
      need k (W-x.gain) j * (actual (logReserve D m) x j * channel D m m) := by
  have h := (hx j).2.1
  have he : reduceWidth k W j = reduceWidth k (W-x.gain) j + x.gain j := by
    simp only [reduceWidth,Pi.sub_apply];ring
  have h₁ := one_le_mul_of_one_le_of_one_le
    (one_le_exp_iff.mpr (hw j)) (one_le_exp_iff.mpr h)
  have hc : (need k W j:ℝ) ≤ 2*(exp (reduceWidth k (W-x.gain) j)*exp (x.gain j)) := by
    unfold need
    rw [he,exp_add]
    linarith only [Nat.ceil_lt_add_one
      (by positivity : 0 ≤ exp (reduceWidth k (W-x.gain) j)*exp (x.gain j)),h₁]
  have wb := p.wire_big hm h
  have a := Nat.le_ceil (exp (reduceWidth k (W-x.gain) j))
  have e : need k W j * reserve D ≤ need k (W-x.gain) j * actual (logReserve D m) x j := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_trans _ (mul_le_mul a wb (by positivity) (by positivity))
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (reserve D))]
  rw [cargo,catalyst,channel,Nat.sub_self,mul_zero,add_zero]
  simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
    Nat.mul_le_mul_right (readers D * height D m) e

end BorderRank.Tracking
