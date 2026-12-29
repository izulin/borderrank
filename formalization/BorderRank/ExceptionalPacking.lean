import BorderRank.ExceptionalSpatial

/-! # Packing at each time scale using the original grid indices -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Planar
variable {k a i j : ℕ} {c U R t s u b : ℝ} {H : Arms} {w : ℝ × ℝ} {q : Triple}
    {y : Position} {I : Type} {S : Finset I} {v : I → ℝ × ℝ} {l : I → ℕ}

theorem card_line (A : Finset ℕ) (hb : 0 ≤ b)
    (h : ∀ i ∈ A, ∀ j ∈ A, (i:ℝ)-j ≤ b) : (A.card:ℝ) ≤ b+1 := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp;linarith
  have sub : A ⊆ Icc (A.min' ha) (A.max' ha) :=
    fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have he : (A.card:ℝ) ≤ ((Icc (A.min' ha) (A.max' ha)).card:ℝ) :=
    by exact_mod_cast card_le_card sub
  have p : A.min' ha ≤ A.max' ha := min'_le _ _ (max'_mem _ _)
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at he
  linarith only [he,h _ (max'_mem _ ha) _ (min'_mem _ ha)]

theorem grid_line {x : I → ℝ} (y : I → ℕ) (hb : 0 ≤ b)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ y i = index (1/M k) (x i))
    (hy : ∀ i ∈ S, ∀ j ∈ S, M k*|x i-x j| ≤ b) : ((S.image y).card:ℝ) ≤ b+2 := by
  rw [show b+2 = b+1+1 by ring]
  apply card_line _ (by linarith)
  intro i hii j hjj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hii
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hjj
  rw [(hx i hi).2,(hx j hj).2,index,index,one_div,div_inv_eq_mul,div_inv_eq_mul]
  have h := Nat.floor_le (mul_nonneg (hx i hi).1 (M_pos k).le)
  have e := Nat.lt_floor_add_one (x j*M k)
  linarith only [h,e,hy i hi j hj,
    mul_le_mul_of_nonneg_left (le_abs_self (x i-x j)) (M_pos k).le]

def addr (k : ℕ) (v : ℝ × ℝ) := plane.code (1/M k) v

structure Cloud (k a : ℕ) (R c U : ℝ) (H : Arms) (w : ℝ × ℝ) (t : ℝ)
    (S : Finset I) (v : I → ℝ × ℝ) (l : I → ℕ) : Prop extends Window k a R c U H w t where
  ok : ∀ i ∈ S, Zone R (v i) ∧ dist (v i) w ≤ width k ∧ block k a (l i)
  unique : Set.InjOn (fun i => addr k (v i)) ↑S

namespace Cloud
variable (f : Cloud k a R c U H w t S v l)
include f

theorem small : (S.card:ℝ) ≤ M k^6 := by
  have g := M_pos k
  have h := f.room.aspect
  have sub : Set.MapsTo (fun i => addr k (v i)) ↑S ↑(plane.codes R (1/M k)) := by
    intro i hi
    have u := (f.ok i hi).1
    exact (plane.valid (by positivity) _ (show v i ∈ plane.region R from
      ⟨⟨(u.vector 2).le,u.2.2.1⟩,⟨(u.vector 0).le,u.2.2.2⟩⟩)).1
  have e : (S.card:ℝ) ≤ ((plane.codes R (1/M k)).card:ℝ) :=
    by exact_mod_cast card_le_card_of_injOn _ sub f.unique
  have b := e.trans (plane.count (by linarith) (by positivity)
    ((div_le_one g).mpr (M_ge k)))
  change _ ≤ ((R+1)/(1/M k))^2 at b
  rw [one_div,div_inv_eq_mul] at b
  have p : R+1 ≤ M k^2 := by
    have h₁ : 2 ≤ M k := by linarith only [f.room.big,f.room.toLarge.p_le]
    linarith only [h₁,f.room.size,f.room.toLarge.p_le,mul_le_mul_of_nonneg_left h₁ g.le]
  exact b.trans ((pow_le_pow_left₀ (by have := f.zone.pos; positivity)
    (mul_le_mul_of_nonneg_right p g.le) 2).trans_eq (by ring))

theorem counts {A : Finset I} (sub : A ⊆ S) (hs : 1 ≤ s) (hu : s ≤ M k)
    (ok : ∀ i ∈ A, Local k H q u s y (logs (v i) (l i))) :
    (A.card:ℝ) ≤ poly k^6*s := by
  let b := 200*poly k^2*√s
  let d (i : I) := addr k (v i)
  let f₁ (i) := (d i).1
  let f₂ (i) := (d i).2
  have hb : 0 ≤ b := by unfold b;positivity
  have h₁ : ((A.image f₁).card:ℝ) ≤ b+2 := by
    apply grid_line (k:=k) (x:=fun i => (v i).1) _ hb
    · exact fun i hi => ⟨((f.ok i (sub hi)).1.vector 2).le,rfl⟩
    intro i hi j hj
    exact spatial f.toWindow hs hu (f.ok i (sub hi)).2.2 (f.ok j (sub hj)).1
        (f.ok j (sub hj)).2.1 (ok _ hi) (ok _ hj) 2
  have h₂ : ((A.image f₂).card:ℝ) ≤ b+2 := by
    apply grid_line (k:=k) (x:=fun i => (v i).2) _ hb
    · exact fun i hi => ⟨((f.ok i (sub hi)).1.vector 0).le,rfl⟩
    intro i hi j hj
    exact spatial f.toWindow hs hu (f.ok i (sub hi)).2.2 (f.ok j (sub hj)).1
        (f.ok j (sub hj)).2.1 (ok _ hi) (ok _ hj) 0
  have inj : Set.InjOn d ↑A := f.unique.mono sub
  have mp : Set.MapsTo d ↑A ↑((A.image f₁) ×ˢ (A.image f₂)) :=
    fun i hi => mem_product.mpr ⟨mem_image_of_mem f₁ hi,mem_image_of_mem f₂ hi⟩
  have e : (A.card:ℝ) ≤ (((A.image f₁) ×ˢ (A.image f₂)).card:ℝ) :=
    by exact_mod_cast card_le_card_of_injOn _ mp inj
  rw [card_product,Nat.cast_mul] at e
  have r : b+2 ≤ poly k^3*√s := by
    have p := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) (poly_ge k))
      (one_le_sqrt.mpr hs)
    unfold b
    linarith only [p,mul_le_mul_of_nonneg_right f.room.big
      (show 0 ≤ poly k^2*√s by positivity)]
  have pp := poly_pos k
  apply (e.trans (mul_le_mul (h₁.trans r) (h₂.trans r) (by positivity) (by positivity))).trans_eq
  rw [← sq,mul_pow,sq_sqrt (zero_le_one.trans hs)]
  ring

end Cloud
end BorderRank.Exceptional.Stop
