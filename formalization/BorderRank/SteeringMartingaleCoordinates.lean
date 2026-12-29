import BorderRank.SteeringMartingaleScale

/-!
# Unwhitened coordinates for the actual split process

The gain map L(z,m) is invertible when all target proportions are
positive. We use L(z,·)⁻¹ followed by projection along z. On zero-sum
vectors its composition with L(z,·) is the identity.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering

def gain (z m : Triple) : Triple := fun i =>
  2*(z (i+1)*m (i+2) + z (i+2)*m (i+1))

def total (z : Triple) := z 0+z 1+z 2

def proj (z v : Triple) : Triple := fun i =>
  z i*(v (i+1)/side z (i+1) + v (i+2)/side z (i+2) - v i/side z i -
    dot (prices z) v)

def coordinate (z : Triple) (x : Position) : Triple :=
  proj z x.gain + Move.unit x.out - z

theorem gain_self (z : Triple) : gain z z = side z := by
  funext i
  unfold gain side
  ring

theorem gain_symm (z m : Triple) : gain z m = gain m z := by
  funext i
  unfold gain
  ring

theorem price_gain (z m : Triple) (hp : ∀ i, 0 < z i) (ht : total z = 1) :
    dot (prices z) (gain z m) = total m := by
  change (1-2*z 0)/(4*z 1*z 2) * (2*(z 1*m 2+z 2*m 1)) +
    (1-2*z 1)/(4*z 2*z 0) * (2*(z 2*m 0+z 0*m 2)) +
    (1-2*z 2)/(4*z 0*z 1) * (2*(z 0*m 1+z 1*m 0)) = total m
  have h₀ := hp 0
  have h₁ := hp 1
  have h₂ := hp 2
  unfold total at *
  field_simp
  linear_combination -4*(m 0*z 1*z 2 + m 1*z 2*z 0 + m 2*z 0*z 1)*ht

theorem proj_gain (z m : Triple) (hp : ∀ i, 0 < z i) (ht : total z = 1) :
    proj z (gain z m) = m - total m • z := by
  have h₀ := hp 0
  have h₁ := hp 1
  have h₂ := hp 2
  funext i
  unfold proj
  rw [price_gain z m hp ht]
  fin_cases i <;> norm_num [gain,side,Fin.reduceAdd] <;> field_simp <;> ring

theorem total_unit (i : Fin 3) : total (Move.unit i) = 1 := by
  fin_cases i <;> norm_num [total,Move.unit]

theorem total_add (x y : Triple) : total (x+y) = total x + total y := by
  simp only [total,Pi.add_apply]
  ring

theorem total_sub (x y : Triple) : total (x-y) = total x - total y := by
  simp only [total,Pi.sub_apply]
  ring

theorem total_smul (a : ℝ) (x : Triple) : total (a • x) = a * total x := by
  simp only [total,Pi.smul_apply,smul_eq_mul]
  ring

theorem dot_add (p x y : Triple) : dot p (x+y) = dot p x + dot p y := by
  simp only [dot,Pi.add_apply]
  ring

theorem dot_sub (p x y : Triple) : dot p (x-y) = dot p x - dot p y := by
  simp only [dot,Pi.sub_apply]
  ring

theorem dot_smul (p x : Triple) (a : ℝ) : dot p (a • x) = a*dot p x := by
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  ring

theorem proj_add (z x y : Triple) : proj z (x+y) = proj z x + proj z y := by
  funext i
  simp only [proj,dot_add,Pi.add_apply]
  ring

theorem proj_sub (z x y : Triple) : proj z (x-y) = proj z x - proj z y := by
  funext i
  simp only [proj,dot_sub,Pi.sub_apply]
  ring

theorem gain_add (z x y : Triple) : gain z (x+y) = gain z x + gain z y := by
  funext i
  simp only [gain,Pi.add_apply]
  ring

theorem gain_smul (z x : Triple) (a : ℝ) : gain z (a • x) = a • gain z x := by
  funext i
  simp only [gain,Pi.smul_apply,smul_eq_mul]
  ring

theorem total_coordinate {z : Triple} (_hp : ∀ i, 0 < z i) (ht : total z = 1)
    (x : Position) : total (coordinate z x) = 0 := by
  have h : dot (prices z) x.gain =
      z 0*(x.gain 1/side z 1+x.gain 2/side z 2-x.gain 0/side z 0) +
      z 1*(x.gain 2/side z 2+x.gain 0/side z 0-x.gain 1/side z 1) +
      z 2*(x.gain 0/side z 0+x.gain 1/side z 1-x.gain 2/side z 2) := by
    unfold total at ht
    unfold dot prices
    simp only [div_eq_mul_inv]
    linear_combination -(x.gain 0*(side z 0)⁻¹ + x.gain 1*(side z 1)⁻¹ +
      x.gain 2*(side z 2)⁻¹)*ht
  rw [coordinate,total_sub,total_add,total_unit,ht]
  simp only [total,proj]
  unfold total at ht
  norm_num [Fin.reduceAdd] at *
  linear_combination -h - dot (prices z) x.gain*ht

/-- Leading part of one phase, with M corrected by both endpoints. -/
def leading (z d m : Triple) (h : ℝ) := gain (z+d) (h • (z+d) + m)

theorem leading_expand (z d m : Triple) (h : ℝ) :
    leading z d m h = gain z (h • z + (2*h) • d + m) + gain d (h • d + m) := by
  funext i
  simp only [leading,gain,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem gain_priceChange (p d m : Triple) (h : ℝ) :
    dot p (gain d (h • d + m)) = priceChange p d m h := by
  change p 0*(2*(d 1*(h*d 2+m 2)+d 2*(h*d 1+m 1))) +
    p 1*(2*(d 2*(h*d 0+m 0)+d 0*(h*d 2+m 2))) +
    p 2*(2*(d 0*(h*d 1+m 1)+d 1*(h*d 0+m 0))) = _
  simp only [priceChange,quad,Pi.add_apply]
  ring

theorem leading_proj {z d m : Triple} (hz : ∀ i, 0 < z i) (ht : total z = 1)
    (hd : total d = 0) (hm : total m = 0) (h : ℝ) :
    proj z (leading z d m h) = (2*h) • d + m + proj z (gain d (h • d + m)) := by
  rw [leading_expand,proj_add,proj_gain z _ hz ht,total_add,total_add,total_smul,total_smul,
    ht,hd,hm,mul_one,mul_zero,add_zero,add_zero]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem leading_price {z d m : Triple} (hz : ∀ i, 0 < z i) (ht : total z = 1)
    (hd : total d = 0) (hm : total m = 0) (h : ℝ) :
    dot (prices z) (leading z d m h) = h + priceChange (prices z) d m h := by
  rw [leading_expand,dot_add,price_gain z _ hz ht,total_add,total_add,total_smul,total_smul,
    ht,hd,hm,mul_one,mul_zero,add_zero,add_zero,gain_priceChange]

namespace Move

def start (z : Triple) (x : Position) := read (prices z) (coordinate z) x
def bias (z : Triple) (s : ℝ) (x : Position) := Phase.bias s (start z x)
def centered (x : Position) (u : Tracked) := u.M - (unit u.pos.out - unit x.out)
def discrepancy (z : Triple) (s t : ℝ) (x : Position) (u : Tracked) :=
  u.pos.gain - x.gain - leading z (bias z s x) (centered x u) (s-t)

theorem bias_center {z : Triple} (hp : ∀ i, 0 < z i) (ht : total z = 1)
    (x : Position) (s : ℝ) : total (bias z s x) = 0 := by
  have h := total_coordinate hp ht x
  unfold total at h
  change (-coordinate z x 0/(2*s)) + (-coordinate z x 1/(2*s)) +
    (-coordinate z x 2/(2*s)) = 0
  rw [← add_div,← add_div,← neg_add,← neg_add,h,neg_zero,zero_div]

theorem centered_total (x : Position) (u : Tracked) (hm : total u.M = 0) :
    total (centered x u) = 0 := by
  rw [centered,total_sub,total_sub,total_unit,total_unit,hm,sub_self,sub_self]

theorem noise_identity {z : Triple} (hp : ∀ i, 0 < z i) (ht : total z = 1)
    {s : ℝ} (hs : 0 < s) (t : ℝ) (x : Position) (u : Tracked) (hm : total u.M = 0) :
    Phase.noise s t (start z x) (start z u.pos) - u.M =
      proj z (gain (bias z s x) ((s-t) • bias z s x + centered x u)) +
      proj z (discrepancy z s t x u) := by
  have hv := leading_proj hp ht (bias_center hp ht x s) (centered_total x u hm) (s-t)
  rw [discrepancy,proj_sub,proj_sub,hv]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have he : 2*(s-t) * bias z s x i = t/s * coordinate z x i - coordinate z x i := by
    change 2*(s-t)*(-coordinate z x i/(2*s)) = _
    field_simp
    ring
  rw [he]
  change coordinate z u.pos i - t/s*coordinate z x i - u.M i = _
  simp only [coordinate,centered,Pi.add_apply,Pi.sub_apply]
  ring

theorem price_identity {z : Triple} (hp : ∀ i, 0 < z i) (ht : total z = 1)
    (s t : ℝ) (x : Position) (u : Tracked) (hm : total u.M = 0) :
    Phase.residual (prices z) s t (start z x) (start z u.pos) =
      dot (prices z) (discrepancy z s t x u) +
      dot (prices z) (gain (bias z s x)
        (centered x u - Phase.noise s t (start z x) (start z u.pos))) := by
  let d := bias z s x
  let e := Phase.noise s t (start z x) (start z u.pos)
  let m := centered x u
  have he : gain d (m-e) = gain d ((s-t) • d + m) - gain d ((s-t) • d + e) := by
    funext i
    simp only [gain,Pi.add_apply,Pi.sub_apply]
    ring
  rw [discrepancy,dot_sub,dot_sub,leading_price hp ht (bias_center hp ht x s)
    (centered_total x u hm),he,dot_sub,gain_priceChange,gain_priceChange]
  change dot (prices z) u.pos.gain-dot (prices z) x.gain-(s-t) -
    priceChange (prices z) d e (s-t) = _
  unfold m d
  ring

end Move
end BorderRank.Steering
