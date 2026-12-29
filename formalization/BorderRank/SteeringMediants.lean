import BorderRank.SteeringTree

/-! Mediant insertion and cutting a partition at a prescribed share. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Steering.Farey

def lo (f : Wedge) := (f.p:ℝ) / f.d
def hi (f : Wedge) := (f.q:ℝ) / f.e
theorem width (f : Wedge) : hi f - lo f = mass f := by
  have a := f.hd
  have b := f.he
  have d : (f.d:ℝ)*f.q = f.p*(f.e:ℝ)+1 := by exact_mod_cast f.det
  unfold lo hi mass
  field_simp
  linarith

def left (f : Wedge) : Wedge :=
  ⟨f.p,f.d,f.p+f.q,f.d+f.e,f.hd,by have := f.hd; omega,f.hp,
    Nat.add_le_add f.hp f.hq,by nlinarith [f.det]⟩

def right (f : Wedge) : Wedge :=
  ⟨f.p+f.q,f.d+f.e,f.q,f.e,by have := f.he; omega,f.he,
    Nat.add_le_add f.hp f.hq,f.hq,by nlinarith [f.det]⟩

inductive Partition (P : ℕ) : Farey → ℝ → ℝ → Prop where
  | basic (f : Wedge) (d : f.d ≤ P) (e : f.e ≤ P) (wide : P < f.d+f.e) :
      Partition P (leaf f) (lo f) (hi f)
  | join {a b : ℕ} {l r : Farey} {x y : ℝ} (pos : 0 < b)
      (lc : Partition P l x ((a:ℝ)/b)) (rc : Partition P r ((a:ℝ)/b) y) :
      Partition P (split a b l r) x y

variable {P : ℕ} {t : Farey} {x y μ : ℝ}

theorem partition (P : ℕ) (f : Wedge) (d : f.d ≤ P) (e : f.e ≤ P) :
    ∃ t, Partition P t (lo f) (hi f) := by
  by_cases w : P < f.d + f.e
  · exact ⟨_,.basic f d e w⟩
  have h : f.d + f.e ≤ P := by omega
  obtain ⟨l,hl⟩ := partition P (left f) d h
  obtain ⟨r,hr⟩ := partition P (right f) h e
  exact ⟨_,.join (a := f.p+f.q) (b := f.d+f.e) (by have := f.hd; omega) hl hr⟩
termination_by P + P - (f.d+f.e)
decreasing_by
  all_goals simp only [left,right]; have := f.hd; have := f.he; omega

theorem Partition.length (h : Partition P t x y) : t.total mass = y-x := by
  induction h with
  | basic f _ _ _ => exact (width f).symm
  | join _ _ _ il ir => rw [total,il,ir]; ring

theorem Partition.range (h : Partition P t x y) :
    x < y ∧ t.All (fun f => x ≤ lo f ∧ hi f ≤ y) := by
  induction h with
  | basic f _ _ _ =>
    have p : 0 < mass f := by have := f.hd; have := f.he; unfold mass; positivity
    exact ⟨sub_pos.mp ((width f).symm ▸ p : 0 < hi f - lo f),le_rfl,le_rfl⟩
  | join _ _ _ il ir =>
    exact ⟨il.1.trans ir.1, il.2.imp (fun _ h => ⟨h.1,h.2.trans ir.1.le⟩),
      ir.2.imp (fun _ h => ⟨il.1.le.trans h.1,h.2⟩)⟩

theorem Partition.valid (h : Partition P t x y) : t.Valid := by
  induction h with
  | basic => trivial
  | @join a b l r u v pos lc rc il ir =>
    refine ⟨il,ir,pos,lc.range.2.imp ?_,rc.range.2.imp ?_⟩
    · intro f h
      have he := f.he
      have z := (div_le_div_iff₀ (by positivity : (0:ℝ) < f.e)
        (by positivity : (0:ℝ) < b)).mp h.2
      rw [mul_comm] at z
      exact_mod_cast z
    · intro f h
      have hd := f.hd
      have z := (div_le_div_iff₀ (by positivity : (0:ℝ) < b)
        (by positivity : (0:ℝ) < f.d)).mp h.1
      rw [mul_comm (f.p:ℝ)] at z
      exact_mod_cast z

theorem area (f : Wedge) (w : P < f.d + f.e) : P ≤ f.d*f.e := by
  have hd := f.hd
  have he := f.he
  zify at w ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (1:ℤ) ≤ f.d by exact_mod_cast hd))
    (sub_nonneg.mpr (show (1:ℤ) ≤ f.e by exact_mod_cast he))]

theorem Partition.areas (h : Partition P t x y) :
    t.All (fun f => P ≤ f.d*f.e ∧ f.d ≤ P ∧ f.e ≤ P) := by
  induction h with
  | basic f d e w => exact ⟨area f w,d,e⟩
  | join _ _ _ il ir => exact ⟨il,ir⟩

theorem Partition.card (h : Partition P t x y) :
    (t.count:ℝ) ≤ (P:ℝ)^2 * (y-x) := by
  induction h with
  | basic f d e w =>
    have hd := f.hd
    have he := f.he
    rw [width,count,Nat.cast_one,mass,← mul_div_assoc,mul_one]
    apply (one_le_div (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.mul_le_mul d e
  | join _ _ _ il ir => rw [count,Nat.cast_add]; linarith


theorem Partition.cut (h : Partition P t x y) (p : 0 < P) (l : x ≤ μ) (r : μ < y) :
    μ - x ≤ 1 / P ∨ ∃ a b u v, Partition P (split a b u v) x y ∧
      u.total mass ≤ μ-x ∧ μ-x ≤ u.total mass + 1 / P := by
  induction h with
  | basic f _ _ w =>
    left
    apply le_trans (sub_le_sub r.le (le_refl _))
    rw [width,mass]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast area f w)
  | @join a b u v x y pos lc rc il ir =>
    by_cases h : μ < (a:ℝ)/b
    · rcases il l h with eq | ⟨c,d,s,t,H,e,f⟩
      · exact .inl eq
      cases H with
      | join hd hs ht =>
        exact .inr ⟨_,_,_,_,.join hd hs (.join pos ht rc),e,f⟩
    · rcases ir (le_of_not_gt h) r with eq | ⟨c,d,s,t,H,e,f⟩
      · exact .inr ⟨_,_,_,_,.join pos lc rc,by rw [lc.length]; linarith,
          by rw [lc.length]; linarith⟩
      cases H with
      | join hd hs ht =>
        exact .inr ⟨_,_,_,_,.join hd (.join pos lc hs) ht,
          by rw [total,lc.length]; linarith,by rw [total,lc.length]; linarith⟩

theorem approx (hP : 10 ≤ P) (hl : 2/(P:ℝ) < μ) (hr : μ < 1-2/(P:ℝ)) :
    ∃ a b l r, (split a b l r).Valid ∧
      (split a b l r).All (fun f => P ≤ f.d*f.e ∧ f.d ≤ P ∧ f.e ≤ P) ∧
      (split a b l r).count ≤ P^2 ∧ (split a b l r).total mass = 1 ∧
      |l.total mass - μ| ≤ 1 / P := by
  let f : Wedge := ⟨0,1,1,1,by decide,by decide,by decide,by decide,by decide⟩
  obtain ⟨t,ht⟩ := partition P f (by change 1 ≤ P; omega) (by change 1 ≤ P; omega)
  rw [show lo f = 0 by simp [lo,f],show hi f = 1 by simp [hi,f]] at ht
  have p : 0 < P := by omega
  have p' : 0 < (1:ℝ)/P := by positivity
  rw [show 2/(P:ℝ) = 2*(1/(P:ℝ)) by ring] at hl hr
  rcases ht.cut p (μ := μ) (by linarith) (by linarith) with he | ⟨a,b,l,r,h,e,v⟩
  · linarith
  refine ⟨a,b,l,r,h.valid,h.areas,?_,by rw [h.length,sub_zero],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have c := h.card
  rw [sub_zero,mul_one] at c
  exact_mod_cast c

end BorderRank.Steering.Farey
