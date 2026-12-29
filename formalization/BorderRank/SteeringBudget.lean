import BorderRank.SteeringPopulation
import BorderRank.SteeringMesh

/-!
Initial scalar budget and reader doubling. One free output length
is allowed, so the estimate only uses the two polynomial inputs.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {a w : Sizes} {W L H K J u k : ℕ} {o : Fin 3}

theorem ranked_dot (F : Type u) [Field F] (W : ℕ) : Ranked W (ThinMatmul.Border.dot F W) := by
  refine ⟨⟨fun _ _ => 1,pt,pt⟩,0,?_⟩
  intro x y z
  dsimp only
  rw [diag_form]
  have he : (∑ i : Fin W, (1 : Polynomial F)*pt y i*pt z i) =
      Polynomial.C ((ThinMatmul.Border.dot F W).val x y z) := by
    simp [pt,apply_ite Polynomial.C,eq_comm]
  rw [he]; exact Lead.exact _

theorem poly_rank (F : Type u) [Field F] (a : Sizes) (o : Fin 3) :
    Ranked (size a) (poly F a o) := by
  unfold size
  fin_cases o
  · exact ((convolution_rank F (a 1) (a 2)).mono (by omega)).cycle.cycle
  · exact ((convolution_rank F (a 2) (a 0)).mono (by omega)).cycle
  · exact (convolution_rank F (a 0) (a 1)).mono (by omega)

def bill (H K W : ℕ) := W*(2*H*(K+2*H))

theorem card_rank (F : Type u) [Field F] (K W : ℕ) (h : 0 < H) :
    Ranked (bill H K W) (card F H K W) :=
  (ranked_dot F W).prod (aux_rank F K h)

theorem start (F : Type u) [Field F] (J : ℕ) (a : Sizes) (o : Fin 3)
    (W K : ℕ) (h : 0 < H) :
    Ranked (J*(size a*(bill H K W)^3)) (copies J (station F a (fun _ => W) o H K)) := by
  have c := card_rank F K W h
  rw [show (bill H K W)^3 = bill H K W*(bill H K W*bill H K W) by ring]
  exact Ranked.prod (Deg.refl _) ((poly_rank F a o).prod
    (c.prod (c.cycle.cycle.prod c.cycle)))

theorem seed (F : Type u) [Field F] {a : Sizes}
    (o : Fin 3) (W C L : ℕ) (hk : 200 ≤ k) (hu : Clock.R k ≤ u) (ha : size a ≤ Clock.M k u) :
    Ranked ((C*(W*(2*(L+2)))^3)*2^u)
      (copies (C*Clock.R k^1000)
        (station F a (fun _ => W) o (Clock.R k^200) (L*Clock.R k^200))) := by
  apply (start F _ a o W _ (by unfold Clock.R; positivity)).mono
  have h := (Nat.mul_le_mul_right (Clock.R k^2200) ha).trans (Clock.M_budget hk hu)
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  exact le_of_eq (by unfold bill; ring)

theorem crop_dot (F : Type u) [Field F] {V m n : ℕ} (h : m*n ≤ V) :
    Deg (ThinMatmul.Border.dot F V)
      ((ThinMatmul.Border.dot F m).prod (ThinMatmul.Border.dot F n)) := by
  refine Deg.select (fun _ => ()) (fun i => pack h i.1 i.2) (fun i => pack h i.1 i.2) ?_
  rintro x ⟨i,j⟩ ⟨l,t⟩
  simp only [Tensor.prod,ThinMatmul.Border.dot,pack_eq]
  split_ifs <;> simp <;> grind

theorem double_card (F : Type u) [Field F] (H K W : ℕ) :
    Deg (card F H K W) (card F H (2*K) (W/2)) := by
  apply ((crop_dot F (Nat.div_mul_le_self W 2)).keep _).trans
  apply (Deg.assoc ..).trans
  exact (Deg.refl _).prod ((Deg.swap ..).trans (enlarge_interval F H K (by decide : 0 < 2)))

theorem double_station (F : Type u) [Field F] (J : ℕ) (a w : Sizes) (o : Fin 3) (H K : ℕ) :
    Deg (copies J (station F a w o H K))
      (copies J (station F a (fun i => w i/2) o H (2*K))) :=
  independently J ((Deg.refl _).prod ((double_card F H K _).prod
    ((double_card F H K _).cycle.cycle.prod (double_card F H K _).cycle)))

end BorderRank.Steering
