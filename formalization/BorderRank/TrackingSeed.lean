import BorderRank.SteeringShapeTensor

/-! Initialize a single run from an exact matrix-product catalyst.
The paid scalar labels cover only the polynomial and three auxiliary
convolutions. Each initial reader uses a constant enlargement. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Steering.Run
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {H K b w l n m d : ℕ} {A B : Tensor F}

theorem deck_of_matrix (F : Type u) [Field F] (x y z : ℕ) :
    Deg (matrix F x y z)
      (deck (ThinMatmul.Border.dot F z) (ThinMatmul.Border.dot F x) (ThinMatmul.Border.dot F y)) := by
  refine Deg.select (fun t => (t.2.1,t.2.2)) (fun t => (t.2.2,t.1)) (fun t => (t.2.1,t.1)) ?_
  rintro ⟨_,u,v⟩ ⟨z,_,b⟩ ⟨w,x,_⟩
  simp only [deck,Tensor.prod,Tensor.cycle,ThinMatmul.Border.dot]
  split_ifs <;> simp <;> grind

theorem trade (F : Type u) [Field F] (h : 0 < H) (hb : 0 < b) (w : ℕ) :
    Deg (copies (6*H^2) (ThinMatmul.Border.dot F (w*b))) (card F H (b*H) w) := by
  have a := aux_rank F H h
  rw [show 2*H*(H+2*H)=6*H^2 by ring] at a
  apply (Deg.prod a (crop_dot F le_rfl)).trans
  apply (Deg.swap ..).trans
  apply (Deg.assoc ..).trans
  exact (Deg.refl _).prod ((Deg.swap ..).trans (enlarge_interval F H H hb))

theorem use (h : Deg (copies d A) B) (m : ℕ) : Deg (copies (m*d) A) (copies m B) :=
  (groups _ le_rfl).trans (independently _ h)

theorem single (A : Tensor F) : Deg (copies 1 A) A := by
  refine Deg.select (fun x => (0,x)) (fun y => (0,y)) (fun z => (0,z)) ?_
  intro i j k;simp [copies,Tensor.prod,diag]

theorem supply_deck (F : Type u) [Field F] (h : 0 < H) (hb : 0 < b) (w : ℕ) :
    Deg (copies (216*H^6) (matrix F (w*b) (w*b) (w*b)))
      (deck (card F H (b*H) w) (card F H (b*H) w) (card F H (b*H) w)) := by
  have t := trade F h hb w
  let a := 6*H^2
  rw [show 216*H^6=1*a*a*a by unfold a;ring]
  exact (independently _ (deck_of_matrix ..)).trans
    ((convert_deck (use t (1*a*a)) (use t (1*a)) (use t 1)).trans (single _))

def cost (a : Sizes) (H : ℕ) := size a*(216*H^6)

theorem init_station (F : Type u) [Field F] (a : Sizes) (o : Fin 3)
    (h : 0 < H) (hb : 0 < b) (w : ℕ) :
    Deg (copies (cost a H) (matrix F (w*b) (w*b) (w*b)))
      (station F a (fun _ => w) o H (b*H)) :=
  (groups _ le_rfl).trans (Deg.prod (poly_rank F a o) (supply_deck F h hb w))

theorem enlarge (F : Type u) [Field F] (w b d : ℕ) :
    Deg (copies (d*d*d) (matrix F (w*b) (w*b) (w*b)))
      (matrix F (d*w*b) (d*w*b) (d*w*b)) := by
  rw [Nat.mul_assoc d w b]
  exact ((Frame.Shape.basic F d d d).keep _).trans (Frame.Shape.join ..)

theorem seed (F : Type u) [Field F] (a : Sizes) (o : Fin 3)
    (h : 0 < H) (hb : 0 < b) (w d : ℕ) :
    Deg (copies (cost a H * (d*d*d)) (matrix F (w*b) (w*b) (w*b)))
      (station F a (fun _ => d*w) o H (b*H)) :=
  (use (enlarge F w b d) _).trans (init_station F a o h hb (d*w))

end BorderRank.Steering.Run
