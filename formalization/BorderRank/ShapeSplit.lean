import BorderRank.ShapeGeometry
import BorderRank.SteeringShapeSplit

/-! The remaining product is below the thin threshold at every
successful exit, including on paths with the largest permitted error. -/
noncomputable section
namespace BorderRank.Steering.Edge
open Real GoodPath.Shape Tripod
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {x y z W s C B D L : ℝ}

def time (k : ℕ) := (Clock.R k:ℝ)*log 2
def reserve (k : ℕ) := 2200*log (Clock.R k)
def boost (C : ℝ) := 16*(1+C)

theorem slack (g : Direction) (s : ℝ) (hs : 0 < s) (C : ℝ) (hc : 0 ≤ C)
    (D : ℝ) (_hd : 0 ≤ D) (hD : s*(1-2*g.z 0)^2 ≤ D)
    {v : Triple} (e : total v = 0) (h : ∀ i, |v i| ≤ C*√s) :
    gain g.z v 1 + gain g.z v 2 ≤ 2*C*√D := by
  have h' : √s * |1-2*g.z 0| ≤ √D := by
    rw [← sqrt_sq_eq_abs,← sqrt_mul hs.le]
    exact sqrt_le_sqrt hD
  rw [correction g v e,mul_assoc]
  calc
    _ ≤ 2 * (|v 0| * |1-2*g.z 0|) := by rw [← abs_mul];gcongr;exact le_abs_self _
    _ ≤ 2 * (C*√s * |1-2*g.z 0|) := by gcongr;exact h 0
    _ = 2*C*(√s*|1-2*g.z 0|) := by ring
    _ ≤ _ := by gcongr

theorem split (g : Direction) (X : Triple) {k n : ℕ}
    (hs : 1 ≤ time k) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hv : reserve k ≤ √(time k))
    (big : (boost C + 2*C + 1) * √(time k) ≤ g.c^2 * time k)
    (hD : time k*(1-2*g.z 0)^2 ≤ D)
    (long : 2*C*√D ≤ L)
    (gap : side g.z 0*time k - q (side g.z 1*time k) (side g.z 2*time k)
      ≤ (1 + boost C/4)*√(time k))
    (cover : ∀ i, X i ≤ side g.z i * time k + side g.z i * Phase.paid (n*log 2) (time k)
      - (if i=0 then boost C*√(time k) else 0) + L) :
    Frame.Shape.Split X g n k C L := by
  intro v e h
  let s := time k
  change ∀ i, |v i| ≤ C*√s at h
  have ps : 0 < s := by unfold s;linarith
  let d : Triple := fun i => side g.z i * s
  let y : Triple := fun i => d i + gain g.z v i - (if i=1 then reserve k else 0)
    - (if i=0 then boost C*√s else 0)
  have hr : 0 ≤ reserve k := mul_nonneg (by norm_num) (log_natCast_nonneg _)
  have pb : 0 ≤ boost C := by unfold boost;positivity
  have pc := g.pos
  have u (i) : 36*g.c^2*s ≤ d i :=
    mul_le_mul_of_nonneg_right (direction_lo g i) ps.le
  have a (i) : d i ≤ s := mul_le_of_le_one_left ps.le
    ((le_abs_self _).trans (g.side_le i))
  have b (i) : |gain g.z v i| ≤ 2*C*√s := by
    rw [mul_assoc];exact gain_bound g h i
  have t (i) : 2*g.c^2*s ≤ y i ∧ y i ≤ 2*s := by
    have r : (if i=1 then reserve k else 0) ≤ √s := by split;exact hv;positivity
    have d' : (if i=0 then boost C*√s else 0) ≤ boost C*√s := by split;exact le_rfl;positivity
    have r' : 0 ≤ (if i=1 then reserve k else 0) := by split <;> positivity
    have w : 0 ≤ (if i=0 then boost C*√s else 0) := by split <;> positivity
    have ub := mul_le_mul_of_nonneg_right (pow_le_one₀ pc.le g.c_le (n := 2)) ps.le
    change _ ≤ g.c^2*s at big
    unfold y
    constructor <;> linarith only [u i,a i,(abs_le.mp (b i)).1,(abs_le.mp (b i)).2,
      big,ub,r,d',r',w,mul_nonneg pb (sqrt_nonneg s),sqrt_nonneg s,
      show 0 ≤ g.c^2*s by positivity]
  have yp (i) := lt_of_lt_of_le (by positivity : 0 < 2*g.c^2*s) (t i).1
  have cmp (i j) : g.c^2*y i ≤ y j := by
    linarith only [(t j).1,mul_le_mul_of_nonneg_left (t i).2 (sq_nonneg g.c)]
  refine ⟨y,yp,cmp 2 1,cmp 1 2,?_,?_,?_⟩
  · have w := q_dist (lt_of_lt_of_le (by positivity) (u 1))
      (lt_of_lt_of_le (by positivity) (u 2)) (yp 1) (yp 2)
    have p : |y 1-d 1| ≤ 2*C*√s+√s := by
      simp only [y,ite_true,show (1:Fin 3) ≠ 0 by decide,ite_false,sub_zero]
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (b 1)).1,(abs_le.mp (b 1)).2,
        show reserve k ≤ √s from hv,hr, sqrt_nonneg s]
    have r : |y 2-d 2| ≤ 2*C*√s := by simpa [y] using b 2
    change y 0 ≤ q (y 1) (y 2)
    have z : y 0 = d 0 + gain g.z v 0 - boost C*√s := by simp [y]
    change d 0 - q (d 1) (d 2) ≤ (1+boost C/4)*√s at gap
    unfold boost at gap z
    linarith only [gap,z,w,p,r,(abs_le.mp (b 0)).2,sqrt_nonneg s,mul_nonneg hc (sqrt_nonneg s)]
  · change y 1 + y 2 ≤ s-reserve k+L
    have l := (slack g s ps C hc D hd hD e h).trans long
    have a : d 1+d 2 ≤ s := by
      unfold d
      linarith only [mul_nonneg ps.le (sq_nonneg (1-2*g.z 0)),
        congrArg (fun x : ℝ => x*s) (long_sides g)]
    simp [y]
    linarith only [a,l]
  · intro i
    change X i ≤ y i + side g.z i * Phase.paid (n*log 2) s - gain g.z v i +
      (if i=1 then reserve k else 0) + L
    apply (cover i).trans
    unfold y d s
    exact le_of_eq (by ring)

end BorderRank.Steering.Edge
