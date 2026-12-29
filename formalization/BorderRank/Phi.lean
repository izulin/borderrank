import BorderRank.Spectral

/-! Price of the best image in a prescribed format (Appendix B). -/
namespace BorderRank
noncomputable section
open Tripod
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 800000

def box (b : Fin 3 → ℕ) : Format := ⟨Fin (b 0),Fin (b 1),Fin (b 2)⟩

variable {K : Type u} [Field K] {h : Arms} {I J : Format}

def Tensor.image (D : Tensor K) (m : Maps K D.shape I) : Tensor K := ⟨I, m.act D.val⟩

theorem Deg.map {A B : Tensor K} (d : A ⊵ B) (m : Maps K B.shape I) :
    A ⊵ B.image m := d.trans (Deg.exactImage m rfl)

/-- Extending each leg by zeros admits a coordinate retraction, even
when a leg has dimension zero. -/
theorem embed_format (A : Tensor K) (x : A.shape.X ↪ I.X)
    (y : A.shape.Y ↪ I.Y) (z : A.shape.Z ↪ I.Z) :
    ∃ m : Maps K A.shape I, A.image m ⊵ A := by
  let m : Maps K A.shape I :=
    ⟨fun a i => point a (x i),fun a i => point a (y i),fun a i => point a (z i)⟩
  refine ⟨m,Deg.select x y z ?_⟩
  intro i j k
  have e {α β : Type} (f : α ↪ β) (a b : α) :
      point (K := K) (f a) (f b) = point a b := by simp [point]
  simp [Tensor.image,Maps.act,m,e]

namespace Contact
variable (s : Contact K h)

def prices (D : Tensor K) (I : Format) : Set ℝ :=
  Set.range fun m : Maps K D.shape I => s.f (D.image m)

def phi (D : Tensor K) (b : Fin 3 → ℕ) : ℝ := sSup (s.prices D (box b))

def nullMap (K : Type u) [Field K] (I J : Format) : Maps K I J :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

theorem prices_ne (D : Tensor K) (I : Format) : (s.prices D I).Nonempty :=
  ⟨_,nullMap K D.shape I,rfl⟩

theorem prices_bdd (D : Tensor K) (I : Format) : BddAbove (s.prices D I) := by
  refine ⟨s.f D,?_⟩
  rintro _ ⟨m,rfl⟩
  exact s.restrict D m

theorem image_le_phi (D : Tensor K) (b : Fin 3 → ℕ) (m : Maps K D.shape (box b)) :
    s.f (D.image m) ≤ s.phi D b :=
  le_csSup (s.prices_bdd _ _) ⟨m,rfl⟩

theorem deg_le_phi {D : Tensor K} {b : Fin 3 → ℕ} {t : Coeff K (box b)}
    (d : D ⊵ ⟨box b,t⟩) : s.f ⟨box b,t⟩ ≤ s.phi D b := by
  by_contra! hz
  obtain ⟨m,hm⟩ := s.approx d hz
  exact hm.not_ge (s.image_le_phi D b m)

theorem phi_nonneg (D : Tensor K) (b : Fin 3 → ℕ) : 0 ≤ s.phi D b :=
  (s.nonneg _).trans (s.image_le_phi D b (nullMap K _ _))

theorem phi_le (D : Tensor K) (b : Fin 3 → ℕ) :
    s.phi D b ≤ (b 0 : ℝ)^h.X * (b 1 : ℝ)^h.Y * (b 2 : ℝ)^h.Z := by
  apply csSup_le (s.prices_ne D (box b))
  rintro _ ⟨m,rfl⟩
  apply (s.bound (D.image m)).trans
  unfold center
  rw [show Fintype.card (D.image m).shape.X = b 0 from Fintype.card_fin _,
    show Fintype.card (D.image m).shape.Y = b 1 from Fintype.card_fin _,
    show Fintype.card (D.image m).shape.Z = b 2 from Fintype.card_fin _]

theorem le_phi {D X : Tensor K} {b : Fin 3 → ℕ} (d : D ⊵ X)
    (hx : Fintype.card X.shape.X ≤ b 0) (hy : Fintype.card X.shape.Y ≤ b 1)
    (hz : Fintype.card X.shape.Z ≤ b 2) : s.f X ≤ s.phi D b := by
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X.shape.X ≤ Fintype.card (Fin (b 0)) by simpa)
  obtain ⟨y⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X.shape.Y ≤ Fintype.card (Fin (b 1)) by simpa)
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X.shape.Z ≤ Fintype.card (Fin (b 2)) by simpa)
  obtain ⟨m,hm⟩ := embed_format (I := box b) X x y z
  exact (s.mono hm).trans (s.deg_le_phi (b := b) (d.map m))

theorem phi_half (D : Tensor K) (b : Fin 3 → ℕ) :
    ∃ m : Maps K D.shape (box b), s.phi D b ≤ 2 * s.f ⟨box b,m.act D.val⟩ := by
  by_cases hpos : 0 < s.phi D b
  · obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup (s.prices_ne D (box b))
      (show s.phi D b / 2 < s.phi D b by linarith)
    exact ⟨m,show s.phi D b ≤ 2 * s.f (D.image m) by linarith⟩
  exact ⟨nullMap K _ _,le_trans (le_of_not_gt hpos)
    (mul_nonneg (by norm_num) (s.nonneg _))⟩

end Contact
end
end BorderRank
