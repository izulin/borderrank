import BorderRank.Common

/-! Transport of shared-leg comparisons under permutations of the three factors. -/
namespace BorderRank
noncomputable section
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u
variable {K : Type u} [Field K] {I J : Format}

def Format.yz (I : Format) : Format := ⟨I.X,I.Z,I.Y⟩
def Format.xy (I : Format) : Format := ⟨I.Y,I.X,I.Z⟩
def Tensor.yz (A : Tensor K) : Tensor K := ⟨A.shape.yz, fun i j k => A.val i k j⟩
def Tensor.xy (A : Tensor K) : Tensor K := ⟨A.shape.xy, fun i j k => A.val j i k⟩

def orient (i : Fin 3) (rev : Bool) (A : ThinMatmul.Border.Tensor K) : Tensor K :=
  let T := if rev then (ofThin A).yz else ofThin A
  if i = 0 then T else if i = 1 then T.yz.xy else T.xy.yz

def Maps.yz (f : Maps K I J) : Maps K I.yz J.yz := ⟨f.x,f.z,f.y⟩
def Maps.xy (f : Maps K I J) : Maps K I.xy J.xy := ⟨f.y,f.x,f.z⟩
def Place.yz (e : Place I J) : Place I.yz J.yz := ⟨e.x,e.z,e.y⟩
def Place.xy (e : Place I J) : Place I.xy J.xy := ⟨e.y,e.x,e.z⟩

theorem swap_sum {α β : Type} [Fintype α] [Fintype β] (x : α → K) (y : β → K)
    (z : α → β → K) : (∑ i, x i * ∑ j, y j * z i j) = ∑ j, y j * ∑ i, x i * z i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Maps.act_xy (f : Maps K I J) (t : Coeff K I) (i j k) :
    f.xy.act (fun x y z => t y x z) i j k = f.act t j i k :=
  swap_sum (f.y i) (f.x j) (fun b a => ∑ c, f.z k c * t a b c)

theorem Maps.act_yz (f : Maps K I J) (t : Coeff K I) (i j k) :
    f.yz.act (fun x y z => t x z y) i j k = f.act t i k j :=
  Finset.sum_congr rfl fun a _ => congrArg (f.x i a * ·)
    (swap_sum (f.z j) (f.y k) (fun c b => t a b c))

theorem Deg.xy {A B : Tensor K} (d : A ⊵ B) : A.xy ⊵ B.xy := by
  intro p hp hzero
  apply d (fun v => p (fun i j k => v j i k)) (hp.subst (fun _ _ _ => .coord _ _ _))
  intro f
  have e := hzero f.xy
  have e' : f.xy.act A.xy.val = (fun i j k => f.act A.val j i k) :=
    funext fun i => funext fun j => funext (f.act_xy A.val i j)
  exact (congrArg p e').symm.trans e

theorem Deg.yz {A B : Tensor K} (d : A ⊵ B) : A.yz ⊵ B.yz := by
  intro p hp hzero
  apply d (fun v => p (fun i j k => v i k j)) (hp.subst (fun _ _ _ => .coord _ _ _))
  intro f
  have e := hzero f.yz
  have e' : f.yz.act A.yz.val = (fun i j k => f.act A.val i k j) :=
    funext fun i => funext fun j => funext (f.act_yz A.val i j)
  exact (congrArg p e').symm.trans e

def dimsXY (b : Fin 3 → ℕ) (i : Fin 3) := if i = 0 then b 1 else if i = 1 then b 0 else b 2
def dimsYZ (b : Fin 3 → ℕ) (i : Fin 3) := if i = 0 then b 0 else if i = 1 then b 2 else b 1
variable {b x y : Fin 3 → ℕ} {D A B : Tensor K} {i j : Fin 3}

theorem Joint.xy (step : Joint i D A B (dimsXY b) (dimsXY x) (dimsXY y))
    (hj : j = if i = 0 then 1 else if i = 1 then 0 else 2) :
    Joint j D.xy A.xy B.xy b x y := by
  intro m n
  obtain ⟨E,F,u,v,⟨a,c,d⟩,l,r,p⟩ := step m.xy n.xy
  refine ⟨E.xy,F.xy,fun i j k => u j i k,fun i j k => v j i k,
    ⟨fun ne => c (by grind),fun ne => a (by grind),fun ne => d (by grind)⟩,?_,?_,?_⟩
  · funext i j k
    exact (congrFun (congrFun (congrFun l j) i) k).trans (m.act_xy A.xy.val j i k)
  · funext i j k
    exact (congrFun (congrFun (congrFun r j) i) k).trans (n.act_xy B.xy.val j i k)
  intro t
  apply (p t).xy.trans
  refine Deg.select (fun a => a) (fun a => a) (fun a => a) ?_
  intro i j k
  exact congrArg₂ (· + ·) ((E.maps K).act_xy (atParam u t) i j k).symm
    ((F.maps K).act_xy (atParam v t) i j k).symm

theorem Joint.yz (step : Joint i D A B (dimsYZ b) (dimsYZ x) (dimsYZ y))
    (hj : j = if i = 0 then 0 else if i = 1 then 2 else 1) :
    Joint j D.yz A.yz B.yz b x y := by
  intro m n
  obtain ⟨E,F,u,v,⟨a,c,d⟩,l,r,p⟩ := step m.yz n.yz
  refine ⟨E.yz,F.yz,fun i j k => u i k j,fun i j k => v i k j,
    ⟨fun ne => a (by grind),fun ne => d (by grind),fun ne => c (by grind)⟩,?_,?_,?_⟩
  · funext i j k
    exact (congrFun (congrFun (congrFun l i) k) j).trans (m.act_yz A.yz.val i k j)
  · funext i j k
    exact (congrFun (congrFun (congrFun r i) k) j).trans (n.act_yz B.yz.val i k j)
  intro t
  apply (p t).yz.trans
  refine Deg.select (fun a => a) (fun a => a) (fun a => a) ?_
  intro i j k
  exact congrArg₂ (· + ·) ((E.maps K).act_yz (atParam u t) i j k).symm
    ((F.maps K).act_yz (atParam v t) i j k).symm

end
end BorderRank
