import BorderRank.SteeringTransit

/-!
A finite-state layer keeps the current position and the phase entrance.
Survival probabilities are evaluated backwards. The exponential discount
is written as a growing factor exp σ, bounded uniformly over the schedule.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Real
universe u

abbrev Live := Position × Position

structure Layer where
  R : ℕ
  H : ℕ
  K : ℕ
  X : ℝ
  σ : ℝ
  len : Position → Sizes
  chance : Live → ℝ
  nonneg : ∀ x, 0 ≤ chance x
  bound : ∀ x, chance x ≤ 1
  positive : 0 < R

namespace Layer

variable {L L' : Layer} {F : Type u} [Field F] {D p r : ℕ}
    {x y : Live} {a : Move} {z : Bool → Live}

def price (L : Layer) := exp L.σ/(L.R:ℝ)^1000
def score (L : Layer) (x : Live) := L.price*L.chance x

def tensor (F : Type u) [Field F] (L : Layer) (x : Live) :=
  station F (L.len x.1) (actual L.X x.2) x.2.out L.H L.K

theorem price_pos (L : Layer) : 0 < L.price := by
  have := L.positive
  unfold price; positivity

theorem credit (L : Layer) (x : Live) : 0 ≤ L.score x ∧ L.score x ≤ L.price :=
  ⟨mul_nonneg L.price_pos.le (L.nonneg x),mul_le_of_le_one_right L.price_pos.le (L.bound x)⟩

theorem scored (h : 0 < L.score x) : 0 < L.chance x :=
  pos_of_mul_pos_right h L.price_pos.le

theorem discount {q : ℝ} (h : L.σ + q ≤ L'.σ) (hR : L'.R = L.R) :
    L.price ≤ exp (-q)*L'.price := by
  have hs := exp_monotone (show L.σ ≤ -q+L'.σ by linarith)
  rw [exp_add] at hs
  rw [price,price,hR,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (by positivity)

theorem branch_value (hσ : L.σ+debit D ≤ L'.σ) (hR : L'.R = L.R)
    (hv : L.chance x ≤ (1-a.θ)*L'.chance (z false)+a.θ*L'.chance (z true)) :
    L.score x ≤ exp (-(debit D))*((1-a.θ)*L'.score (z false)+a.θ*L'.score (z true)) := by
  apply (mul_le_mul (discount hσ hR) hv (L.nonneg x)
    (mul_nonneg (exp_pos _).le L'.price_pos.le)).trans
  exact le_of_eq (by unfold score; ring)

structure MoveConditions (L L' : Layer) (D p r : ℕ) : Prop where
  lo : 10 ≤ D
  hi : D ≤ L.R
  denominator : p+2 ≤ 4*D^6
  height : 10*D^30 ≤ L.H
  interval : D^30*(L.H+(D^30)^2) ≤ L.K
  stage : L'.R = L.R
  drop : L'.H = L.H-4*D^30
  raise : L'.K = L.K+2*D^30
  wire : L'.X ≤ L.X-debit D
  discount : L.σ+debit D ≤ L'.σ
  run : ∀ x, 0 < L.chance x → ∃ (a : Move) (z : Bool → Live),
    (∀ i, 0 < L.len x.1 i) ∧ (p+2)*r=size (L.len x.1) ∧
    (∀ q i, L.len x.1 i = L'.len (z q).1 i + if i=a.target then r else 0) ∧
    (∀ i, D^110 ≤ actual L.X x.2 i) ∧
    a.θ = 1/((p:ℝ)+2) ∧ (∀ q, Follows a x.2 q (z q).2) ∧
    L.chance x ≤ (1-a.θ)*L'.chance (z false)+a.θ*L'.chance (z true)

theorem MoveConditions.work [Infinite F] (h : MoveConditions L L' D p r)
    (x : Live) (hx : 0 < L.score x) :
    Stock.convert (tensor F L x) (tensor F L') (L.score x) L'.score
      (2*(D:ℝ)^60*L'.price) := by
  obtain ⟨a,z,hs,sz,hv,hw,hθ,hy,hc⟩ := h.run x (scored hx)
  have hl (q : Bool) : L'.len (z q).1 = L'.len (z false).1 := by
    funext i
    have := hv q i
    have := hv false i
    omega
  exact execute h.lo h.denominator h.height h.interval hs sz (hv false) hw hθ h.wire
    (y:=fun q => (z q).2) (z:=z) hy
    (by intro q; unfold tensor;rw [h.drop,h.raise,hl]) (fun _ => L'.credit _)
    (branch_value h.discount h.stage hc)

structure ScaleConditions (L L' : Layer) (M : ℕ) (Λ : ℝ) : Prop where
  stage : L.R=2*L'.R
  min : 2^200 ≤ L.R
  lo : 2 ≤ Λ
  hi : Λ ≤ 4
  height : Resize.near L.R L.H ((L.R:ℝ)^200)
  interval : Resize.near L.R L.K (Λ*(L.R:ℝ)^230)
  nextHeight : Resize.near L.R M (((L.R:ℝ)/2)^200)
  nextInterval : Resize.near L.R L'.K (Λ*((L.R:ℝ)/2)^230)
  crop : L'.H = M-2*2^2200
  wire : L'.X ≤ L.X+30*log 2-reduction L.R
  discount : L.σ+reduction L.R ≤ L'.σ
  run : ∀ x, 0 < L.chance x → ∃ y : Live,
    (∀ i, L.R^150 ≤ actual L.X x.2 i) ∧
    Slack (L.len x.1) (L'.len y.1) x.2.out M L'.K (2^2200) ∧
    (∀ i, y.2.gain i ≤ x.2.gain i) ∧ y.2.out=x.2.out ∧ L.chance x ≤ L'.chance y

theorem ScaleConditions.credit {M : ℕ} {Λ : ℝ} (h : ScaleConditions L L' M Λ)
    (hv : L.chance x ≤ L'.chance y) :
    L.score x ≤ exp (-(reduction L.R))*L'.score y/2^1000 := by
  have hσ := h.discount
  have he := exp_monotone (show L.σ ≤ -(reduction L.R)+L'.σ by linarith)
  rw [exp_add] at he
  unfold score price
  rw [h.stage,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  rw [h.stage] at he
  have hR := L'.positive
  field_simp
  linarith only [mul_le_mul he hv (L.nonneg x) (by positivity)]

theorem ScaleConditions.work [Infinite F] {M : ℕ} {Λ : ℝ} (h : ScaleConditions L L' M Λ)
    (x : Live) (hx : 0 < L.score x) :
    Stock.convert (tensor F L x) (tensor F L') (L.score x) L'.score
      (2*(L.R:ℝ)^100*L'.price) := by
  obtain ⟨y,hw,hs,hy,ho,hv⟩ := h.run x (scored hx)
  exact scale_step h.min h.lo h.hi h.height h.interval h.nextHeight h.nextInterval
    hw hs h.wire (x:=x.2) (y:=y.2) hy ho (z:=y)
    (by unfold tensor;rw [h.crop]) (L'.credit y) (h.credit hv)

structure DoubleConditions (L L' : Layer) : Prop where
  stage : L'.R=L.R
  height : L'.H=L.H
  interval : L'.K=2*L.K
  wire : L'.X ≤ L.X-log 2
  discount : L.σ ≤ L'.σ
  run : ∀ x, 0 < L.chance x → ∃ y : Live, L'.len y.1=L.len x.1 ∧
    (∀ i, y.2.gain i ≤ x.2.gain i) ∧ y.2.out=x.2.out ∧ L.chance x ≤ L'.chance y

theorem DoubleConditions.work (h : DoubleConditions L L') (x : Live) (hx : 0 < L.score x) :
    Stock.convert (tensor F L x) (tensor F L') (L.score x) L'.score 0 := by
  obtain ⟨y,hl,hy,ho,hv⟩ := h.run x (scored hx)
  have e : L.price ≤ L'.price := by
    unfold price;rw [h.stage]
    exact div_le_div_of_nonneg_right (exp_monotone h.discount) (by positivity)
  exact double_step h.wire (x:=x.2) (y:=y.2) hy ho (z:=y)
    (by unfold tensor;rw [h.height,h.interval,hl])
    (mul_le_mul e hv (L.nonneg x) L'.price_pos.le)

end Layer
end BorderRank.Steering
