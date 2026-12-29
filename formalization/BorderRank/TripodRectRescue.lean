import BorderRank.TripodRectResidual

/-! An early terminal rule paid from high price credit. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Density BorderRank.Exceptional
open Shape (Direction)
open Walk (Size Leg)
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] [Infinite K] {g : Direction} {h : Arms}
  {s : Contact K h} {L B₀ C d B Λ α P t w : ℝ} {J M k a n i : ℕ}
  {H : ℕ → ℝ} {S : Finset ℕ} {x y : Position}

theorem forward (g : Direction) (as : List Move) (x : Position) :
    (Move.run as x).All (fun z => depth g.z x ≤ depth g.z z) := by
  induction as generalizing x with
  | nil => exact le_rfl
  | cons a as ih =>
    have b (r : Bool) : (Move.run as (a.advance x r)).All
        (fun z => depth g.z x ≤ depth g.z z) := by
      apply all_imp (ih _)
      intro z hz
      apply le_trans _ hz
      unfold depth dot
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (a.gain_mono x r 0) (g.price_nonneg 0))
        (mul_le_mul_of_nonneg_left (a.gain_mono x r 1) (g.price_nonneg 1)))
        (mul_le_mul_of_nonneg_left (a.gain_mono x r 2) (g.price_nonneg 2))
    exact ⟨b false,b true⟩

theorem legs_add (a b : Triple) (j : Leg) :
    Stop.legs (a+b) j = Stop.legs a j + Stop.legs b j := by
  rcases Walk.leg_cases j with rfl|rfl|rfl <;> norm_num [Stop.legs] <;> ring

namespace Frame
variable {U u : ℝ} (f : Frame g h L w B₀ C d)
include f

theorem rescue_space (x : Position) (v : Triple) (hv : total v = 0)
    (eq : v = α • axis - (coordinate g.z x + g.z - Move.unit x.out))
    (hi : w*i+t+depth g.z x = Λ)
    (j : Leg) :
    Stop.legs (rayAt g w i + (t • side g.z + Steering.gain g.z v)) j +
      Stop.legs x.gain j + 2 ≤ goal h Λ (width L B₀ C*d) α j := by
  rw [legs_add,legs_add,rayAt,ray_legs f.leg,ray_legs f.leg,gain_legs f.leg hv,
    leg_exact f.leg,goal]
  have a : v j = α * axis j - (coordinate g.z x j + g.z j - Move.unit x.out j) := by
    rw [eq]; rfl
  linarith only [congrArg (fun r => dimRate h j*r) hi,
    congrArg (fun r => Walk.rho h j*r) a,
    mul_nonneg (Walk.rho_pos h j).le
      (zero_le_one.trans (one_le_mul_of_one_le_of_one_le f.width_ge f.scale))]

omit [Infinite K] in
theorem rescue_pay (kpt : Saved L B₀ C d J M (fee K g w) S)
    (v : Stop.Histogram g (meshSlots M))
    (q : Funded C Λ (normalizer M d (fee K g w) S) u ⌈L⌉₊ M k)
    {E : ℝ} (e : w*i+t+depth g.z x = Λ)
    (hz : exp E*fee K g w i * √(mass S (fee K g w)/(M*logarithm (d^2) M)) ≤ exp (depth g.z x-u))
    (y : Triple) (hy : (br (Stop.product K y):ℝ) ≤ exp E * exp t) (j : Leg) :
    br (Stop.product K (rayAt g w i + y)) ≤ v.lens k j := by
  let P := normalizer M d (fee K g w) S
  have hp : 0 ≤ P := by unfold P normalizer; positivity
  have h₁ : exp E*fee K g w i ≤ exp (depth g.z x-u)*P := by
    have a := mul_le_mul_of_nonneg_right hz hp
    rw [mul_assoc (exp E*fee K g w i),show √(mass S (fee K g w)/(M*logarithm (d^2) M))*P =
      1 from kpt.normalizer_cancel,mul_one] at a
    exact a
  have h₂ : (br (Stop.product K (rayAt g w i)):ℝ) * br (Stop.product K y) * exp u ≤ exp Λ * P := by
    calc
      _ ≤ (br (Stop.product K (rayAt g w i)):ℝ) * (exp E*exp t) * exp u := by gcongr
      _ = exp E * fee K g w i * (exp (w*i)*exp t*exp u) := by unfold fee;field_simp
      _ ≤ exp (depth g.z x-u)*P*(exp (w*i)*exp t*exp u) := by gcongr
      _ = _ := by rw [← e,exp_sub,exp_add,exp_add];field_simp
  have ca : 0 < ⌈L⌉₊ := Nat.ceil_pos.mpr f.pos
  apply (Stop.rank_add K _ _).trans
  apply (Nat.mul_le_mul_left_iff ca).mp
  apply le_trans _ (f.lens v k j)
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul_iff_left₀ (exp_pos u)).mp
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans
  apply le_trans _ q.need
  unfold required
  change _ ≤ 2*C*(⌈L⌉₊:ℝ)*exp Λ*P
  linarith only [mul_le_mul_of_nonneg_right f.bound
      (show 0 ≤ (⌈L⌉₊:ℝ)*exp Λ*P by positivity),
    show 0 ≤ (⌈L⌉₊:ℝ)*exp Λ*P by positivity]

theorem rescue (s : Contact K h) (kpt : Saved L B₀ C d J M (fee K g w) S)
    (v : Stop.Histogram g (meshSlots M))
    (q : Funded C Λ (normalizer M d (fee K g w) S) u ⌈L⌉₊ M k)
    (fill : Fill.{u} L U)
    (ht : U*(1+‖offset g.z α x‖) ≤ Λ-w*i-depth g.z x)
    (htd : d^2 ≤ Λ-w*i-depth g.z x)
    (hz : exp (U*(1+log ((Λ-w*i-depth g.z x)/d^2)+‖offset g.z α x‖^2/(Λ-w*i-depth g.z x)))*
      fee K g w i * √(mass S (fee K g w)/(M*logarithm (d^2) M)) ≤ exp (depth g.z x-u)) :
    Stop.Yield s (goal h Λ (width L B₀ C*d) α) 0 (v.lens k) x (exp (Λ-3)/2) := by
  let z := α • axis - (coordinate g.z x + g.z - Move.unit x.out)
  let T := Λ-w*i-depth g.z x
  let y := T • side g.z + Steering.gain g.z z
  let D := rayAt g w i + y
  have he : w*i+T+depth g.z x = Λ := by unfold T;ring
  have zt : total z = 0 := by
    unfold z
    rw [total_sub,total_smul,total_sub,total_add,total_coordinate g.positive g.normalized,
      g.normalized,total_unit]
    norm_num [total,axis]
  have zl : ‖z‖ ≤ ‖offset g.z α x‖+2 := by
    rw [show z = -(offset g.z α x) + (Move.unit x.out-g.z) by unfold z offset; abel]
    apply (norm_add_le _ _).trans
    rw [norm_neg]
    exact add_le_add le_rfl ((norm_sub_le _ _).trans (by linarith [Move.unit_le x.out,g.small]))
  obtain ⟨py,ub⟩ := fill (K:=K) g h f.leg f.low f.cheap T _ d z (norm_nonneg _) ht f.scale f.unit htd zl zt
  have pd (j : Leg) : 0 ≤ D j := by
    have a := g.positive (j+1)
    have b := g.positive (j+2)
    have c := f.fast
    exact add_nonneg (by simp only [rayAt,Pi.smul_apply,smul_eq_mul,side];positivity) (py j).le
  have step := Stop.terminal (s:=s) (m:=1) (x:=x) (q:=D+x.gain) (a:=v.lens k)
    (r:=Walk.roundCap D) (c:=goal h Λ (width L B₀ C*d) α)
    (fun j _ => by rw [one_mul]; exact f.rescue_pay kpt v q he hz y ub j)
    (fun j => by rw [add_sub_cancel_right];exact Nat.le_ceil _)
    (fun j => by
      rw [Nat.cast_one,one_mul]
      apply (mul_le_mul_of_nonneg_right (rounded_dim D pd j) (exp_pos _).le).trans
      rw [← exp_add]
      apply le_trans _ (Nat.le_ceil _)
      apply exp_le_exp.mpr
      have a : Stop.legs D j + Stop.legs x.gain j + 2 ≤ _ := f.rescue_space x z zt rfl he j
      linarith only [a])
  obtain ⟨n,pn,ok⟩ := step
  refine ⟨n,pn,fun a b p p' r r' fit => le_trans ?_ (ok a b p p' r r' fit)⟩
  have zero : Stop.rate h 0 = 0 := by norm_num [Stop.rate,Walk.price,Stop.legs]
  have pay : Stop.rate h (D+x.gain) = Λ := by
    unfold D y rayAt
    rw [rate_add,rate_add,rate_add,ray_price f.leg,ray_price f.leg,gain_price f.leg zt,
      price_exact f.leg,add_zero]
    exact he
  rw [zero,exp_zero,mul_one,Nat.cast_one,one_mul,pay]
  exact (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2)).trans
    (exp_le_exp.mpr (by linarith))

end Frame
end BorderRank.Tripod.Capped.Rect
