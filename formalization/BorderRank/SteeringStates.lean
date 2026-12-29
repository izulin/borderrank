import BorderRank.SteeringMartingaleSplit

/-! Counting the distinct rounded states used for pooling. -/
namespace BorderRank.Steering.Position
noncomputable section
set_option autoImplicit false
open scoped Classical

def grid (R C : ℕ) (c : Triple) (x : Position) :=
  ∀ i, (∃ k : ℤ, x.gain i = k / (R:ℝ)^13) ∧ |x.gain i - c i| ≤ C * (R:ℝ)

def width (R C : ℕ) := (2*C+3)*R^14

def decode (R C : ℕ) (c : ℝ) (j : Fin (width R C)) : ℝ :=
  ((j.val:ℝ) - (C*R^14:ℕ) + ⌊c*(R:ℝ)^13⌋) / (R:ℝ)^13

theorem recover {R C : ℕ} (hr : 1 ≤ R) {x c : ℝ}
    (e : ∃ k : ℤ, x = k / (R:ℝ)^13) (h : |x-c| ≤ C*(R:ℝ)) :
    ∃ i, decode R C c i = x := by
  obtain ⟨k,rfl⟩ := e
  have a := mul_le_mul_of_nonneg_right (abs_le.mp h).1 (show (0:ℝ) ≤ (R:ℝ)^13 by positivity)
  have b := mul_le_mul_of_nonneg_right (abs_le.mp h).2 (show (0:ℝ) ≤ (R:ℝ)^13 by positivity)
  rw [sub_mul,div_mul_cancel₀ _ (by positivity)] at a b
  let m := k + (C*R^14:ℕ) - ⌊c*(R:ℝ)^13⌋
  have ml : 0 ≤ m := by
    have l : (0:ℝ) ≤ k + ((C*R^14:ℕ):ℝ) - ⌊c*(R:ℝ)^13⌋ := by
      push_cast
      linarith [Int.floor_le (c*(R:ℝ)^13)]
    unfold m; exact_mod_cast l
  have mu : m < (width R C:ℤ) := by
    have t : (1:ℝ) ≤ (R:ℝ)^14 := one_le_pow₀ (by exact_mod_cast hr)
    have u : (k:ℝ) + ((C*R^14:ℕ):ℝ) - ⌊c*(R:ℝ)^13⌋ < (width R C:ℝ) := by
      unfold width
      push_cast
      linarith [Int.lt_floor_add_one (c*(R:ℝ)^13)]
    unfold m; exact_mod_cast u
  refine ⟨⟨m.toNat,by omega⟩,?_⟩
  have q : (m.toNat:ℝ) = (k:ℝ) + ((C*R^14:ℕ):ℝ) - ⌊c*(R:ℝ)^13⌋ := by
    have z : (m.toNat:ℤ) = k + (C*R^14:ℕ) - ⌊c*(R:ℝ)^13⌋ := Int.toNat_of_nonneg ml
    exact_mod_cast z
  simp only [decode,q]
  ring

abbrev State (R C : ℕ) := Fin 3 × (Fin 3 → Fin (width R C))

def readState (R C : ℕ) (c : Triple) (s : State R C) : Position :=
  ⟨s.1,fun i => decode R C (c i) (s.2 i)⟩

theorem read_grid {R C : ℕ} (hr : 1 ≤ R) {c : Triple} {x : Position} (h : grid R C c x) :
    ∃ s, readState R C c s = x := by
  choose a ha using fun i => recover hr (h i).1 (h i).2
  exact ⟨(x.out,a),congrArg (Position.mk x.out) (funext ha)⟩

theorem cover {R : ℕ} (hr : 1 ≤ R) (C : ℕ) (c d : Triple) :
    ∃ l : List (Position × Position), l.length ≤ 9 * (2*C+3)^6 * R^84 ∧
      ∀ x y, grid R C c x → grid R C d y → (x,y) ∈ l := by
  let states := (Finset.univ : Finset (State R C × State R C)).toList
  refine ⟨states.map (fun p => (readState R C c p.1,readState R C d p.2)),?_,?_⟩
  · apply le_of_eq
    unfold states
    rw [List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_prod]
    have eq : Fintype.card (State R C) = 3 * width R C ^ 3 := by
      unfold State
      rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rw [eq,width]
    ring
  · intro x y hx hy
    obtain ⟨a,rfl⟩ := read_grid hr hx
    obtain ⟨b,rfl⟩ := read_grid hr hy
    exact List.mem_map.mpr ⟨(a,b),by simp [states],rfl⟩

end
end BorderRank.Steering.Position
