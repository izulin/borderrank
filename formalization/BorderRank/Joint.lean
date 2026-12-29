import BorderRank.Orient
/-! Appendix B. A triangular decomposition supplies both polynomial
families, in any of the six orders of the tensor factors. -/
namespace BorderRank
noncomputable section
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u
variable {K : Type u} [Field K] {I J L : Format}

namespace Triangle

def mix (A : Coeff K I) (x : I.X → K) (y : I.Y → K) (z : I.Z → K) :=
  ∑ i, x i * ∑ j, y j * ∑ k, z k * A i j k

theorem kill [Infinite K] (A : Tensor K) (f g : Maps K A.shape J)
    (eq : f.x = g.x) (hz : ∀ i j k, mix A.val (f.x i) (f.y j) (g.z k) = 0) :
    A ⊵ ⟨J,f.act A.val + g.act A.val⟩ := by
  refine Deg.curve (fun i j k => C ((f.act A.val + g.act A.val) i j k) +
    X * C (mix A.val (f.x i) (g.y j) (f.z k))) (by intros; simp) ?_
  intro t ht
  refine ⟨⟨f.x,fun j a => f.y j a + t * g.y j a,fun k a => f.z k a + t⁻¹ * g.z k a⟩,?_⟩
  intro i j k
  simp only [eval_add,eval_C,eval_mul,eval_X,Pi.add_apply]
  rw [← add_zero (f.act A.val i j k + g.act A.val i j k + t * _),
    ← mul_zero t⁻¹, ← hz i j k]
  simp only [Maps.act,mix,← eq,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  field_simp
  ring

def affine {α β : Type} (f g : α → β → K) (t : K) :=
  fun i a => (1-t) * f i a + t * g i a

def line (D : Tensor K) (m : Maps K D.shape J) (x y : J.X → D.shape.X → K) :
    Coeff K[X] J := fun i j k =>
  (1-X) * C (mix D.val (x i) (m.y j) (m.z k)) +
    X * C (mix D.val (y i) (m.y j) (m.z k))

theorem line_spec (D : Tensor K) (m : Maps K D.shape J) (x y : J.X → D.shape.X → K) (t : K) :
    atParam (line D m x y) t = ({m with x := affine x y t} : Maps K D.shape J).act D.val := by
  funext i j k
  simp only [line,atParam,eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C,mix,Maps.act,affine]
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

def evalMap {A B : ThinMatmul.Border.Tensor K} (f : ThinMatmul.Border.Maps A B) :
    Maps K (ofThin A).shape (ofThin B).shape :=
  ⟨fun i a => eval 0 (f.x i a),fun j a => eval 0 (f.y j a),fun k a => eval 0 (f.z k a)⟩

theorem eval_form (A : ThinMatmul.Border.Tensor K) (x y z) :
    mix (ofThin A).val (fun a => eval 0 (x a)) (fun a => eval 0 (y a))
      (fun a => eval 0 (z a)) = eval 0 (A.form x y z) := by
  simp only [ofThin, mix, ThinMatmul.Border.Tensor.form,eval_finsetSum,eval_mul,eval_C,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

structure Split (A B D : Tensor K) where
  l : Maps K A.shape B.shape
  r : Maps K A.shape D.shape
  low : l.act A.val = B.val
  high : r.act A.val = D.val
  zero : ∀ x j k, mix A.val x (l.y j) (r.z k) = 0

def split {A B D : ThinMatmul.Border.Tensor K} (t : ThinMatmul.Border.Tri A B D) :
    Split (ofThin A) (ofThin B) (ofThin D) where
  l := evalMap t.low
  r := evalMap t.high
  low := by
    funext i j k
    exact (eval_form A (t.low.x i) (t.low.y j) (t.low.z k)).trans (by rw [t.left,eval_C])
  high := by
    funext i j k
    exact (eval_form A (t.high.x i) (t.high.y j) (t.high.z k)).trans (by rw [t.right,eval_C])
  zero := by
    intro x j k
    have a := eval_form A (fun i => C (x i)) (t.low.y j) (t.high.z k)
    simp only [eval_C,t.zero,eval_zero] at a
    exact a


variable {A B D : Tensor K}

theorem Split.zero_comp (s : Split A B D) (x : A.shape.X → K)
    (f : Maps K B.shape J) (g : Maps K D.shape J) (j : J.Y) (k : J.Z) :
    mix A.val x ((f.comp s.l).y j) ((g.comp s.r).z k) = 0 := by
  let M : Format := ⟨Unit,B.shape.Y,D.shape.Z⟩
  let N : Format := ⟨Unit,J.Y,J.Z⟩
  let l : Maps K A.shape M := ⟨fun _ => x,s.l.y,s.r.z⟩
  let p : Maps K M N := ⟨point, f.y,g.z⟩
  have e : l.act A.val = 0 := funext fun _ => funext fun j => funext (s.zero x j)
  have y := p.act_comp l A.val
  rw [e] at y
  have z : p.act 0 = 0 := by funext i j k; simp [Maps.act]
  rw [z] at y
  have hx : (p.comp l).x () = x := by funext a; simp [Maps.comp,p,l,M,point]
  have u : mix A.val ((p.comp l).x ()) ((p.comp l).y j) ((p.comp l).z k) = 0 :=
    congrFun (congrFun (congrFun y ()) j) k
  rw [hx] at u
  exact u

theorem with_x (E : Place I J) (e : I.X ≃ J.X) (he : E.x = e.toEmbedding)
    (m : Maps K L I) (a : J.X → L.X → K) :
    (E.maps K).comp {m with x := fun i => a (e i)} =
      {((E.maps K).comp m) with x := a} := by
  have e' : ((E.maps K).comp {m with x := fun i => a (e i)}).x = a := by
    funext i j
    change ∑ l, point i (E.x l) * a (e l) j = _
    rw [he]
    exact (e.sum_comp (fun b => point i b * a b j)).trans (point_sum i (fun b => a b j))
  exact congrArg (fun u => Maps.mk (I := L) (J := J) u
    ((E.maps K).comp m).y ((E.maps K).comp m).z) e'

theorem joint_aux [Infinite K] {b x y : Fin 3 → ℕ} (s : Split A B D)
    (E : Place (box x) (box b)) (F : Place (box y) (box b))
    (e : (box x).X ≃ (box b).X) (f : (box y).X ≃ (box b).X)
    (he : E.x = e.toEmbedding) (hf : F.x = f.toEmbedding)
    (sep : Separate 0 E F) : Joint 0 A B D b x y := by
  intro m n
  let l := m.comp s.l
  let r := n.comp s.r
  let u := (E.maps K).comp l
  let v := (F.maps K).comp r
  let a := fun i => u.x (f i)
  let z := fun i => v.x (e i)
  have hu (i) : u.x (e i) = l.x i := by
    funext k
    change ∑ j, point (e i) (E.x j) * l.x j k = _
    simp [he,point]
  have hv (i) : v.x (f i) = r.x i := by
    funext k
    change ∑ j, point (f i) (F.x j) * r.x j k = _
    simp [hf,point]
  refine ⟨E,F,line A l l.x z,line A r a r.x,sep,?_,?_,?_⟩
  · rw [line_spec, show affine l.x z 0 = l.x by funext i j; simp [affine]]
    exact (m.act_comp s.l A.val).trans (by rw [s.low])
  · rw [line_spec, show affine a r.x 1 = r.x by funext i j; simp [affine]]
    exact (n.act_comp s.r A.val).trans (by rw [s.high])
  intro t
  let w := affine u.x v.x t
  have l' : affine l.x z t = fun i => w (e i) := by funext i j; simp [w,affine,hu,z]
  have r' : affine a r.x t = fun i => w (f i) := by funext i j; simp [w,affine,hv,a]
  unfold combine
  rw [line_spec,line_spec,l',r',← Maps.act_comp,← Maps.act_comp,
    with_x E e he l w,with_x F f hf r w]
  refine kill A {u with x := w} {v with x := w} rfl ?_
  intro i j k
  have g := s.zero_comp (w i) ((E.maps K).comp m) ((F.maps K).comp n) j k
  have asso {O P Q R : Format} (m : Maps K Q R) (n : Maps K P Q) (p : Maps K O P) :
      (m.comp n).comp p = m.comp (n.comp p) := by
    have h {α β : Type} [Fintype α] [Fintype β] (x : α → K) (y : α → β → K)
        (z : β → K) : (∑ j, (∑ i, x i * y i j) * z j) = ∑ i, x i * ∑ j, y i j * z j := by
      simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    simp only [Maps.comp,h]
  rw [asso,asso] at g
  exact g


theorem split_dims {m n l : ℕ} (h : m+n=l) :
    ∃ (e : Fin m ↪ Fin l) (f : Fin n ↪ Fin l), ∀ a b, e a ≠ f b := by
  let t := Fintype.equivFinOfCardEq (α := Fin m ⊕ Fin n) (show _ = l by simp [h])
  refine ⟨⟨fun i => t (.inl i),fun i j p => Sum.inl.inj (t.injective p)⟩,
    ⟨fun i => t (.inr i),fun i j p => Sum.inr.inj (t.injective p)⟩,?_⟩
  intro a b p
  cases t.injective p

theorem joint_X [Infinite K] {b x y : Fin 3 → ℕ} (s : Split A B D)
    (hx : x 0 = b 0) (hy : y 0 = b 0)
    (a : x 1 + y 1 = b 1) (c : x 2 + y 2 = b 2) :
    Joint 0 A B D b x y := by
  obtain ⟨m,n,h⟩ := split_dims a
  obtain ⟨p,q,k⟩ := split_dims c
  exact joint_aux s ⟨(finCongr hx).toEmbedding,m,p⟩ ⟨(finCongr hy).toEmbedding,n,q⟩
    (finCongr hx) (finCongr hy) rfl rfl ⟨fun v => (v rfl).elim,fun _ => h,fun _ => k⟩

theorem joint_X' [Infinite K] {b x y : Fin 3 → ℕ} (s : Split A B D)
    (rev : Bool) (hx : x 0 = b 0) (hy : y 0 = b 0)
    (a : x 1 + y 1 = b 1) (c : x 2 + y 2 = b 2) :
    Joint 0 (if rev then A.yz else A) (if rev then B.yz else B)
      (if rev then D.yz else D) b x y := by
  cases rev
  · exact joint_X s hx hy a c
  · exact Joint.yz (i := 0) (joint_X s hx hy c a) rfl
end Triangle

theorem joint_tri [Infinite K] {A B D : ThinMatmul.Border.Tensor K} {b x y : Fin 3 → ℕ}
    (i : Fin 3) (rev : Bool) (t : ThinMatmul.Border.Tri A B D)
    (hx : x i = b i) (hy : y i = b i) (sum : ∀ k, k ≠ i → x k + y k = b k) :
    Joint i (orient i rev A) (orient i rev B) (orient i rev D) b x y := by
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases3 with rfl | rfl | rfl
  · exact Triangle.joint_X' (Triangle.split t) rev hx hy (sum 1 (by decide)) (sum 2 (by decide))
  · exact Joint.xy (i := 0) (Joint.yz (i := 0) (Triangle.joint_X' (Triangle.split t) rev
      hx hy (sum 2 (by decide)) (sum 0 (by decide))) rfl) rfl
  · exact Joint.yz (i := 1) (Joint.xy (i := 0) (Triangle.joint_X' (Triangle.split t) rev
      hx hy (sum 0 (by decide)) (sum 1 (by decide))) rfl) rfl

end
end BorderRank
