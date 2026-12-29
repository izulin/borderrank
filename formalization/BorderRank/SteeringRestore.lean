import BorderRank.SteeringFarey
import BorderRank.SteeringSlab

/-!
Return from weighted to ordinary multiplication in a Farey sector.  We
inflate x, then exchange x and y to reuse the same interpolation lemma.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering

open ThinMatmul.Border
universe u
variable {G K H J k l P : ℕ} {F : Type u} [Field F]

def ypos (w : Band H J) := J + excess w - xpos w

theorem xy_add (w : Band H J) : xpos w + ypos w = J + excess w :=
  Nat.add_sub_of_le (xpos_le w)

theorem aux_yx (F : Type u) [Field F] (x : Band H 0) (y z : Band H J) :
    (aux F H J).val x y z =
     if ypos x + ypos y = ypos z ∧ xpos x + xpos y = xpos z then 1 else 0 := by
  have := xy_add x; have := xy_add y; have := xy_add z
  dsimp only
  split_ifs <;> first | rfl | omega

namespace Wedge

variable (f : Wedge)

def plain : Height where
  deg := f.deg
  mono h := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
  super a b c d := by unfold deg; simp [Nat.mul_add]; omega
  cap := id
  fits := by
    intro a b n h
    have := Nat.le_mul_of_pos_left a f.hd
    have := Nat.le_mul_of_pos_left b f.he
    simp only [id]
    unfold deg at h
    omega

def partialHeight (hk : 0 < k) : Height where
  deg i j := f.deg (j/k) i
  mono h := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  super := by
    intro a b c d
    have h : b/k + d/k ≤ (b+d)/k := by rw [Nat.add_div hk]; omega
    have := Nat.mul_le_mul_left f.d h
    unfold deg
    rw [Nat.mul_add f.e]
    rw [Nat.mul_add] at this
    omega
  cap n := n*k
  fits := by
    intro a b n h
    unfold deg at h
    have := Nat.le_mul_of_pos_left a f.he
    have := Nat.le_mul_of_pos_left (b/k) f.hd
    exact ⟨lt_of_lt_of_le (by omega : a < n) (Nat.le_mul_of_pos_right _ hk),
      (Nat.div_lt_iff_lt_mul hk).mp (by omega)⟩

theorem first_stretch (F : Type u) [Field F] [Infinite F] (hk : 0 < k) :
    Deg ((diag F k).prod (f.weighted F G K)) ((f.partialHeight hk).slab F G K) := by
  apply f.plain.stretch (G:=G) (K:=K) (T:=(f.partialHeight hk).slab F G K)
    hk Height.b Height.b Height.b Height.a Height.a Height.a
  · exact fun t => t.property.1
  · exact fun t => t.property.2
  · intro x y z
    simp [and_comm]

/-- The exact lattice condition on the requested ordinary reader band. -/
def fits (G K H J k l : ℕ) : Prop := ∀ x y, J ≤ x+y → x+y < J+H →
   K ≤ f.deg (x/k) (y/l) ∧ f.deg (x/k) (y/l) < K+G

theorem restore (F : Type u) [Field F] [Infinite F] (hk : 0 < k) (hl : 0 < l)
    (h : f.fits G K H J k l) :
    Deg ((diag F (k*l)).prod (f.weighted F G K)) (aux F H J) := by
  have valid (t : Band H J) := h (xpos t) (ypos t)
    (by rw [xy_add]; omega) (by rw [xy_add]; have := excess_lt t; omega)
  have prod : Deg (diag F (k*l)) ((diag F l).prod (diag F k)) := by
    rw [Nat.mul_comm k l]
    exact diag_prod F l k
  apply (prod.keep _).trans
  apply (Deg.assoc ..).trans
  apply ((Deg.refl _).prod (f.first_stretch F hk)).trans
  exact (f.partialHeight hk).stretch (K:=K) (G:=G)
    hl ypos ypos ypos xpos xpos xpos (fun t => (valid t).1) (fun t => (valid t).2)
    (aux_yx F)

/-- With d,e as dilation factors it suffices to add d+e to the bottom
cutoff while keeping the top cutoff fixed. -/
theorem fits_exact (hmin : K+f.d+f.e ≤ J) (hmax : J+H ≤ K+G) :
    f.fits G K H J f.d f.e := by
  intro x y hlo hhi
  have hx := Nat.lt_mul_div_succ x f.hd
  have hy := Nat.lt_mul_div_succ y f.he
  rw [Nat.mul_add,Nat.mul_one] at hx hy
  have := Nat.mul_div_le x f.d
  have := Nat.mul_div_le y f.e
  unfold deg
  omega

theorem sector_restore (F : Type u) [Field F] [Infinite F] {L W : ℕ}
    (hd : K+H ≤ f.d*f.e*L) (hg : G+f.d+f.e ≤ H)
    (hw : (W-1)*L ≤ f.origin K+f.room K) (hmin : f.d+f.e ≤ 2*P)
    (hfill : H ≤ G+2*P) (hH : 4*P ≤ H) :
    Deg ((diag F (f.d*f.e)).prod (sector F K (heldPoint hg)))
      ((aux F (H-4*P) (K+2*P)).prod (ThinMatmul.Border.dot F W)) := by
  apply ((Deg.refl _).prod (translate F hd hg hw)).trans
  apply (Deg.unassoc ..).trans
  exact (f.restore F f.hd f.he (f.fits_exact (by omega) (by omega))).keep _

end Wedge
end BorderRank.Steering
