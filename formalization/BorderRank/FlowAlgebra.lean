import BorderRank.FlowWave
noncomputable section
namespace BorderRank.Tripod.Capped.Rect.HeatFlow
open Real Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace Wave
variable {m n : ℕ} {t r : ℝ}

def C (a : ℝ) := Wave.scale a (.atom 0 le_rfl)
def shift (x : ℝ) (h : 0 ≤ x) : Wave → Wave
  | .atom y k => .atom (x+y) (add_nonneg h k)
  | .plus u v => .plus (shift x h u) (shift x h v)
  | .scale a u => .scale a (shift x h u)
def prod (u : Wave) : Wave → Wave
  | .atom x h => u.shift x h
  | .plus v w => .plus (prod u v) (prod u w)
  | .scale a v => .scale a (prod u v)

def ds (u : Wave) : ℕ → Wave
  | 0 => u
  | n+1 => (u.ds n).slope

def D (u : Wave) (n : ℕ) (r : ℝ) := at0 r (u.ds n)
@[simp] theorem D0 (u : Wave) (r : ℝ) : u.D 0 r = at0 r u := rfl

@[simp] theorem C_run (a : ℝ) : run m t r (C a) = a := by simp [C,run,ray]
@[simp] theorem atC (a : ℝ) : at0 r (C a) = a := C_run _
@[simp] theorem at_atom (x : ℝ) (h) : at0 r (.atom x h) = exp (-x*r) := by simp [at0,run,ray]
@[simp] theorem at_plus (u v : Wave) : at0 r (u.plus v) = at0 r u + at0 r v := rfl
@[simp] theorem at_sub (u v : Wave) : at0 r (u.sub v) = at0 r u - at0 r v := run_sub _ _ _ _ _
@[simp] theorem at_scale (u : Wave) (c : ℝ) : at0 r (u.scale c) = c*at0 r u := rfl

theorem at_shift (u : Wave) (x : ℝ) (h) : at0 r (u.shift x h) = at0 r u*exp (-x*r) := by
  induction u with
  | atom y k => simp only [shift,at_atom,← exp_add];congr 1;ring
  | plus u v a b => simp [shift,a,b,add_mul]
  | scale c u a => simp [shift,a,mul_assoc]

@[simp] theorem at_prod (u v : Wave) : at0 r (u.prod v) = at0 r u * at0 r v := by
  induction v with
  | atom y k => simp [prod,at_shift]
  | plus v w a b => simp [prod,a,b,mul_add]
  | scale c v a => simp [prod,a,mul_left_comm]

theorem hasD (u : Wave) (i : ℕ) (x : ℝ) : HasDerivAt (u.D i) (u.D (i+1) x) x := by
  have h := (u.ds i).spatial 0 le_rfl x
  rw [start] at h
  exact h

theorem D_C (a : ℝ) (n : ℕ) : (C a).D (n+1) r = 0 := by
  induction n generalizing r with
  | zero => exact ((C a).hasD 0 r).unique (by
      rw [show (C a).D 0 = (fun _ => a) by ext;simp]
      exact hasDerivAt_const r _)
  | succ n ih =>
    exact ((C a).hasD (n+1) r).unique (by
      rw [show (C a).D (n+1) = (fun _ => 0) by ext;apply ih]
      exact hasDerivAt_const r _)

theorem D_add (u v : Wave) (n : ℕ) : (u.plus v).D n r = u.D n r + v.D n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    exact ((u.plus v).hasD n r).unique (by
      rw [show (u.plus v).D n = u.D n + v.D n by ext;exact ih]
      exact (u.hasD n r).add (v.hasD n r))

theorem D_scale (u : Wave) (a : ℝ) (n : ℕ) : (u.scale a).D n r = a*u.D n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    exact ((u.scale a).hasD n r).unique (by
      rw [show (u.scale a).D n = fun x => a*u.D n x by ext;exact ih]
      exact (u.hasD n r).const_mul _)

theorem D_sub (u v : Wave) (n : ℕ) : (u.sub v).D n r = u.D n r - v.D n r := by
  simp [sub,D_add,D_scale,sub_eq_add_neg]

theorem D_atom (x : ℝ) (h : 0 ≤ x) (n : ℕ) :
    (Wave.atom x h).D n r = (-x)^n * exp (-x*r) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have u := (((hasDerivAt_id' r).const_mul (-x)).exp.const_mul ((-x)^n))
    exact ((Wave.atom x h).hasD n r).unique (by
      rw [show (Wave.atom x h).D n = fun t => (-x)^n*exp (-x*t) by ext;exact ih]
      convert u using 1;ring)

theorem D_prod (u v : Wave) (n : ℕ) :
    (u.prod v).D n r =
      ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*u.D i r*v.D (n-i) r := by
  induction u with
  | plus x y hx hy =>
    have eq (n : ℕ) (r : ℝ) : ((x.plus y).prod v).D n r =
        ((x.prod v).plus (y.prod v)).D n r := by
      induction n generalizing r with
      | zero => simp [add_mul]
      | succ n ih =>
        exact (((x.plus y).prod v).hasD n r).unique (by
          rw [show ((x.plus y).prod v).D n = ((x.prod v).plus (y.prod v)).D n by ext;apply ih]
          apply hasD)
    rw [eq,D_add,hx,hy]
    simp [D_add,mul_add,add_mul,Finset.sum_add_distrib]
  | scale a x hx =>
    have eq (n : ℕ) (r : ℝ) : ((x.scale a).prod v).D n r =
        ((x.prod v).scale a).D n r := by
      induction n generalizing r with
      | zero => simp [mul_assoc]
      | succ n ih =>
        exact (((x.scale a).prod v).hasD n r).unique (by
          rw [show ((x.scale a).prod v).D n = ((x.prod v).scale a).D n by ext;apply ih]
          apply hasD)
    rw [eq,D_scale,hx,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [D_scale];ring
  | atom x hx =>
    induction v with
    | plus u v a b =>
      simp only [prod,D_add] at *
      rw [a,b]
      simp [mul_add,Finset.sum_add_distrib]
    | scale a u h =>
      simp only [prod,D_scale] at *
      rw [h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    | atom y hy =>
      simp only [prod,shift,D_atom,show -(y+x) = -x + -y by ring]
      rw [add_pow,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_mul,exp_add];ring

end Wave
end BorderRank.Tripod.Capped.Rect.HeatFlow
