import BorderRank.BridgeProduct
import OAI.LinearAlgebra.MatrixExponent.Spectral.Transport

/-! The ordinary binary wires in the three orientations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BorderRank.Bridge
open OAI.LinearAlgebra.MatrixExponent
open Spectral.Tensor
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

theorem of_link (T : Tensor K) (a b : Fin 3)
    (project : ∀ s, (raw T).leg s → Slot Unit n)
    (lift : ∀ s, Slot Unit n → (raw T).leg s)
    (eq : ∀ x : (∀ s, (raw T).leg s), T.val (x 0) (x 1) (x 2) = link K a b n (fun s => project s (x s)))
    (back : ∀ x : Fin 3 → Slot Unit n,
      link K a b n x = T.val (lift 0 (x 0)) (lift 1 (x 1)) (lift 2 (x 2))) :
    tensor T = wire K a b n := by
  rw [← array_link]
  apply le_antisymm
  · refine Spectral.Raw.Restricts.pullback project fun x => ?_
    exact (raw_coeff _ _).trans ((eq x).trans (Spectral.Raw.coeff_ofTable _ _ _).symm)
  refine Spectral.Raw.Restricts.pullback lift fun x => ?_
  exact (Spectral.Raw.coeff_ofTable _ _ _).trans
    ((back x).trans (raw_coeff T (fun s => lift s (x s))).symm)

theorem xy (K : Type) [Field K] (hn : 0 < n) :
    tensor (mm K 1 n 1) = wire K 0 1 n := by
  let z : Fin n := ⟨0,hn⟩
  apply of_link (mm K 1 n 1) 0 1
    (atThree (fun x : Fin 1 × Fin n => ((),x.2,z)) (fun y : Fin n × Fin 1 => ((),z,y.1))
      (fun _ => ((),z,z)))
    (atThree (fun x => (0,x.2.1)) (fun y => (y.2.2,0)) (fun _ => (0,0)))
  · intro x
    let p : Fin 1 × Fin n := x 0
    let q : Fin n × Fin 1 := x 1
    let r : Fin 1 × Fin 1 := x 2
    change (if p.1=r.1 ∧ p.2=q.1 ∧ q.2=r.2 then 1 else 0 : K) = if p.2=q.1 then 1 else 0
    simp [Subsingleton.elim p.1 r.1,Subsingleton.elim q.2 r.2]
  intro x
  change (if (x 0).2.1=(x 1).2.2 then 1 else 0 : K) =
    if (0:Fin 1)=0 ∧ (x 0).2.1=(x 1).2.2 ∧ (0:Fin 1)=0 then 1 else 0
  simp

theorem yz (K : Type) [Field K] (hn : 0 < n) :
    tensor (mm K 1 1 n) = wire K 1 2 n := by
  let z : Fin n := ⟨0,hn⟩
  apply of_link (mm K 1 1 n) 1 2
    (atThree (fun _ => ((),z,z)) (fun y : Fin 1 × Fin n => ((),y.2,z))
      (fun t : Fin 1 × Fin n => ((),z,t.2)))
    (atThree (fun _ => (0,0)) (fun y => (0,y.2.1)) (fun t => (0,t.2.2)))
  · intro x
    let p : Fin 1 × Fin 1 := x 0
    let q : Fin 1 × Fin n := x 1
    let r : Fin 1 × Fin n := x 2
    change (if p.1=r.1 ∧ p.2=q.1 ∧ q.2=r.2 then 1 else 0 : K) = if q.2=r.2 then 1 else 0
    simp [Subsingleton.elim p.1 r.1,Subsingleton.elim p.2 q.1]
  intro x
  change (if (x 1).2.1=(x 2).2.2 then 1 else 0 : K) =
    if (0:Fin 1)=0 ∧ (0:Fin 1)=0 ∧ (x 1).2.1=(x 2).2.2 then 1 else 0
  simp

theorem xz (K : Type) [Field K] (hn : 0 < n) :
    tensor (mm K n 1 1) = wire K 0 2 n := by
  let z : Fin n := ⟨0,hn⟩
  apply of_link (mm K n 1 1) 0 2
    (atThree (fun x : Fin n × Fin 1 => ((),x.1,z)) (fun _ => ((),z,z))
      (fun t : Fin n × Fin 1 => ((),z,t.1)))
    (atThree (fun x => (x.2.1,0)) (fun _ => (0,0)) (fun t => (t.2.2,0)))
  · intro x
    let p : Fin n × Fin 1 := x 0
    let q : Fin 1 × Fin 1 := x 1
    let r : Fin n × Fin 1 := x 2
    change (if p.1=r.1 ∧ p.2=q.1 ∧ q.2=r.2 then 1 else 0 : K) = if p.1=r.1 then 1 else 0
    simp [Subsingleton.elim p.2 q.1,Subsingleton.elim q.2 r.2]
  intro x
  change (if (x 0).2.1=(x 2).2.2 then 1 else 0 : K) =
    if (x 0).2.1=(x 2).2.2 ∧ (0:Fin 1)=0 ∧ (0:Fin 1)=0 then 1 else 0
  simp

theorem zero_price (s : Spectrum K) (T : Tensor K)
    (empty : ∀ i j k, T.val i j k = 0) : s.f T = 0 := by
  have eq : T = ⟨T.shape,0⟩ := congrArg (Tensor.mk T.shape) (funext fun i =>
    funext fun j => funext (empty i j))
  exact (congrArg s.f eq).trans (s.zero _)

theorem wires (f : Spectral.Tensor K (Fin 3) →+* ℝ) (hf : Monotone f) (h : Tripod.Arms)
    (a : Spectral.Tensor.dist f 0 1 = h.X + h.Y)
    (b : Spectral.Tensor.dist f 1 2 = h.Y + h.Z)
    (c : Spectral.Tensor.dist f 0 2 = h.X + h.Z) : Wires h (spectrum f hf) := by
  constructor <;> intro n <;> rcases n.eq_zero_or_pos with eq | hn
  · subst n
    rw [Nat.cast_zero,Real.zero_rpow (add_pos h.Xpos h.Ypos).ne']
    exact zero_price _ _ fun i _ _ => Fin.elim0 i.2
  · change f (tensor _) = _
    rw [xy K hn,price_wire f hf _ _ hn,a]
  · subst n
    rw [Nat.cast_zero,Real.zero_rpow (add_pos h.Ypos h.Zpos).ne']
    exact zero_price _ _ fun _ j _ => Fin.elim0 j.2
  · change f (tensor _) = _
    rw [yz K hn,price_wire f hf _ _ hn,b]
  · subst n
    rw [Nat.cast_zero,Real.zero_rpow (add_pos h.Xpos h.Zpos).ne']
    exact zero_price _ _ fun i _ _ => Fin.elim0 i.1
  change f (tensor _) = _
  rw [xz K hn,price_wire f hf _ _ hn,c]

end BorderRank.Bridge
