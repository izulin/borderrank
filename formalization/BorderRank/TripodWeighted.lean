import BorderRank.TripodSpacing

/-! Redistributing the common prefix cost to one leg gives exponents
summing to one. Applying the unweighted bound to rescaled dimensions
then charges each mixed block to its three output prices. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Real
variable {n : ℕ} {h : Arms} {Q : ℝ}

theorem shift (h : Arms) {x y z m : ℝ} (px : 0 < x) (py : 0 < y)
    (pz : 0 < z) (pm : 0 < m) (eq : m = x ∨ m = y ∨ m = z) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ b ≤ h.Y ∧ c ≤ h.Z ∧ a+b+c=1 ∧
       m * (x/m)^h.X * (y/m)^h.Y * (z/m)^h.Z = x^a * y^b * z^c := by
  have e :
      m * (x/m)^h.X * (y/m)^h.Y * (z/m)^h.Z = x^h.X * y^h.Y * z^h.Z / m^h.A := by
    rw [Real.div_rpow px.le pm.le,Real.div_rpow py.le pm.le,Real.div_rpow pz.le pm.le]
    have t := Real.rpow_add pm (h.X+h.Y) h.Z
    rw [h.length,Real.rpow_add pm,Real.rpow_one,Real.rpow_add pm] at t
    apply (eq_div_iff (by positivity : m^h.A ≠ 0)).mpr
    calc
      _ = x^h.X * y^h.Y * z^h.Z * (m*m^h.A) / (m^h.X*m^h.Y*m^h.Z) := by ring
      _ = _ := by rw [t]; field_simp
  rw [e]
  rcases eq with hx|hy|hz
  · refine ⟨h.X-h.A,h.Y,h.Z,sub_nonneg.mpr ((div_lt_one h.Xpos).mp h.tlt).le,
      h.Ypos.le,h.Zpos.le,le_rfl,le_rfl,by linarith [h.length],?_⟩
    rw [hx,Real.rpow_sub px]
    ring
  · refine ⟨h.X,h.Y-h.A,h.Z,h.Xpos.le,sub_nonneg.mpr ((div_lt_one h.Ypos).mp h.ult).le,
      h.Zpos.le,sub_le_self _ h.Apos.le,le_rfl,by linarith [h.length],?_⟩
    rw [hy,Real.rpow_sub py]
    ring
  refine ⟨h.X,h.Y,h.Z-h.A,h.Xpos.le,h.Ypos.le,
    sub_nonneg.mpr ((div_lt_one h.Zpos).mp h.vlt).le,le_rfl,sub_le_self _ h.Apos.le,
    by linarith [h.length],?_⟩
  rw [hz,Real.rpow_sub pz]
  ring

theorem price_product {x y z a b c : ℝ} (px : 0 < x) (py : 0 < y) (pz : 0 < z)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c) (sum : a+b+c=1) :
    x^a*y^b*z^c ≤ x+y+z := by
  have w : 0 < x+y+z := by positivity
  calc
    _ ≤ (x+y+z)^a * (x+y+z)^b * (x+y+z)^c := by gcongr <;> linarith
    _ = _ := by rw [← Real.rpow_add w,← Real.rpow_add w,sum,Real.rpow_one]

def Weighted (Q g : ℝ) (q D : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.val = j.val+1 → 16*Q * (max 1 (q i/q j))^g * D j ≤ D i

theorem charge {X Y Z q : Fin n → ℝ} (px : ∀ i, 0 ≤ X i) (py : ∀ i, 0 ≤ Y i)
    (pz : ∀ i, 0 ≤ Z i) (pq : ∀ i, 0 < q i) (hq : 1 ≤ Q)
    (bound : ∀ i, X i * Y i * Z i ≤ Q * q i)
    (sy : Weighted Q h.Y q Y) (sz : Weighted Q h.Z q Z)
    {i j k : Fin n} (e : j ≤ i ∧ k ≤ i ∧ (j ≠ i ∨ k ≠ i))
    {x y z m : ℝ} (lx : 0 < x) (ly : 0 < y) (lz : 0 < z) (lm : 0 < m)
    (eq : m = x ∨ m = y ∨ m = z) :
    m * (x/m)^h.X * (y/m)^h.Y * (z/m)^h.Z * (X i*Y j*Z k) ≤
      (x*q i+y*q j+z*q k) * (1/16:ℝ)^((i.val-j.val)+(i.val-k.val)) := by
  obtain ⟨a,b,c,pa,pb,pc,by',cz,sum,ps⟩ := shift h lx ly lz lm eq
  have localBound (t : Fin n) :
      X t / (q t)^a * (Y t / (q t)^b) * (Z t / (q t)^c) ≤ Q * 1 := by
    rw [mul_one,div_mul_div_comm,div_mul_div_comm,← Real.rpow_add (pq t),
      ← Real.rpow_add (pq t),sum,Real.rpow_one]
    exact (div_le_iff₀ (pq t)).mpr (bound t)
  have decay := cross
    (fun t => div_nonneg (px t) (Real.rpow_nonneg (pq t).le a))
    (fun t => div_nonneg (py t) (Real.rpow_nonneg (pq t).le b))
    (fun t => div_nonneg (pz t) (Real.rpow_nonneg (pq t).le c))
    (fun _ => zero_le_one) hq localBound (adjusted pq py hq pb by' sy)
    (adjusted pq pz hq pc cz sz) e
  rw [one_mul] at decay
  have pi := pq i
  have pj := pq j
  have pk := pq k
  rw [ps]
  calc
    _ = ((x*q i)^a * (y*q j)^b * (z*q k)^c) *
      (X i / (q i)^a * (Y j / (q j)^b) * (Z k / (q k)^c)) := by
      rw [Real.mul_rpow lx.le pi.le,Real.mul_rpow ly.le pj.le,Real.mul_rpow lz.le pk.le]
      field_simp
    _ ≤ _ := by
      have := px i
      have := py j
      have := pz k
      exact mul_le_mul (price_product (by positivity) (by positivity) (by positivity)
        pa pb pc sum) decay (by positivity) (by positivity)

end BorderRank.Tripod.Sharing
