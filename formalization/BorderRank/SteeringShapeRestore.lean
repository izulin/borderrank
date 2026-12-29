import BorderRank.SteeringShapePrice

/-! Use a common product in every branch, reserving the first side.
The splits can choose different threshold products, provided they all
pay for these same three residual dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option exponentiation.threshold 3000
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open Real ThinMatmul.Border GoodPath.Shape
universe u
variable {F : Type u} [Field F] {g : Direction} {d k n j : ℕ} {a : Sizes}
    {L Q : ℝ} {A : Frame d k} {x : Position} {X : Triple}

def padding (c L : ℝ) := ⌈2*exp (shift c + ceiling + L)⌉₊
def extra (c Q L : ℝ) := replicas Q c L * (padding c L * padding c L * padding c L)
def hold (k : ℕ) (i : Fin 3) := if i=1 then reserve k else 0
def target (X : Triple) (k : ℕ) : Sizes := fun i => ⌈exp (X i - hold k i)⌉₊
def block (F : Type u) [Field F] (X : Triple) (k : ℕ) :=
  matrix F (target X k 1) (target X k 2) (target X k 0)

theorem payment {y v : Triple} {u : ℕ} {i : Fin 3}
    (h : exp (x.gain i - ceiling) ≤ 2*u)
    (hgain : side g.z i*Phase.paid (n*log 2) (Clock.R k*log 2) - gain g.z v i -
      shift g.c ≤ x.gain i)
    (hX : X i ≤ y i + side g.z i*Phase.paid (n*log 2) (Clock.R k*log 2) - gain g.z v i +
      hold k i + L) :
    target X k i ≤ (⌈exp (y i)⌉₊ * padding g.c L) * u := by
  apply Nat.ceil_le.mpr
  push_cast
  have e : X i - hold k i ≤ y i + (shift g.c + ceiling + L) + (x.gain i - ceiling) := by
    linarith
  apply (exp_monotone e).trans
  rw [exp_add,exp_add]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ exp (y i)*exp (shift g.c+ceiling+L))).trans
  rw [show exp (y i)*exp (shift g.c+ceiling+L)*(2*(u:ℝ)) =
    exp (y i)*(2*exp (shift g.c+ceiling+L))*u by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)) (by positivity)

theorem contribute (thin : Thin F Q g.c) (hq : 1 ≤ Q)
    (t : Test g.κ d) (hg : Large g d k) (hj : Clock.R k ≤ d+j)
    (h : A.Valid j (Clock.R k)) (ha : Narrow g k (Clock.R k) a)
    (hx : wireTest g.κ d j x) (hn : ∀ i, 0 ≤ x.gain i)
    (legs : ∃ v : Triple, total v=0 ∧ (∀ i, |v i| ≤ deviation g.c * √(Clock.R k * log 2)) ∧
      ∀ i, side g.z i * Phase.paid (n*log 2) (Clock.R k*log 2) -
        gain g.z v i - shift g.c ≤ x.gain i)
    (sp : Split X g n k (deviation g.c) L) :
    supply (Clock.R k) (block F X k) (extra g.c Q L) (station F a (actual A.width x) x.out A.H A.K) := by
  have hr : 32 ≤ Clock.R k := by have := hg.scale;have := Clock.large hg.scale;omega
  obtain ⟨hh,hK⟩ := useful h hr
  have large (i : Fin 3) : A.H^2 ≤ actual A.width x i := by
    apply (Nat.pow_le_pow_left h.sizes.high 2).trans
    rw [← pow_mul]
    exact wide_wire t hr hj h hx hn i
  obtain ⟨m,u,hm,hu,dg⟩ := finish F x.out A.K hh large (fun i _ => size_at hg ha i)
  have ne := (h.sizes.exit hr (by have := h.moves;omega)).1
  have ht : Clock.R k^200 ≤ 2*A.H := by
    exact_mod_cast (Resize.basics hr (by positivity) ne).1
  refine ⟨m,supply_count ht hm,?_⟩
  obtain ⟨v,vt,vn,vg⟩ := legs
  obtain ⟨y,yp,yl,yr,yz,ys,yi⟩ := sp v vt vn
  obtain ⟨r,hrank,dy⟩ := thin _ _ _ (yp _) (yp _) (yp _).le yl yr yz
  let P := padding g.c L
  have hpad := (dy.prod (basic F P P P)).transfer (join ..)
  have cap := Nat.mul_le_mul_right (P*P*P) (repeat_pays (g:=g) hg.scale hq hrank ys)
  rw [mul_right_comm _ (scalars g k)] at cap
  have hside (i : Fin 3) : target X k i ≤ (⌈exp (y i)⌉₊ * P)*u i := by
    have hw := (show 1 ≤ A.H^2 by nlinarith).trans (large i)
    exact payment (recovered h hr hw (hu i)) (vg i) (yi i)
  exact outer _ hpad cap (hside 1) (hside 2) (hside 0) dg

theorem restore (F : Type u) [Field F] (X : Triple) (k : ℕ) :
    Deg (copies (Clock.R k^2200) (block F X k)) (matrix F ⌈exp (X 1)⌉₊
      ⌈exp (X 2)⌉₊ ⌈exp (X 0)⌉₊) := by
  have q : ⌈exp (X 1)⌉₊ ≤ Clock.R k^2200 * target X k 1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,Nat.cast_pow,← reserve_exact]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil (exp (X 1-reserve k))) (exp_pos _).le)
    rw [← exp_add,add_sub_cancel]
  have h := identify F q (target X k 2) (target X k 0)
  simpa only [block,target,hold,show (2:Fin 3)≠1 by decide,show (0:Fin 3)≠1 by decide,
    ite_false,sub_zero] using h

end BorderRank.Steering.Frame.Shape
