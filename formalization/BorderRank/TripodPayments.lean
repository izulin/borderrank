import BorderRank.TripodPorts
/-! Locality and bijectivity conserve the number of bits at each receiver. -/
namespace BorderRank.Tripod.Cycle
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {m l : ℕ} {R : Type} [DecidableEq R] [Fintype R] {d e : R → ℕ} {r : Copy m → R}

abbrev Fiber (r : Copy m → R) (k : R) := {c // r c = k}
abbrev State (r : Copy m → R) (e : R → ℕ) (k : R) (l : ℕ) :=
  Fin (2^(e k)) × (Fiber r k → Fin (2^l))

def pin (k : R) (a : State r e k l) : Labels e × Plain m l :=
  (Function.update (fun _ => ⟨0,by positivity⟩ : Labels e) k a.1,
    fun c => if h : r c = k then a.2 ⟨c,h⟩ else ⟨0,by positivity⟩)

omit [Fintype R] in
theorem pin_inj (k : R) : Function.Injective (pin (r := r) (e := e) (l := l) k) := by
  intro a b eq
  apply Prod.ext
  · simpa [pin] using congrArg (fun z : Labels e × Plain m l => z.1 k) eq
  · funext c
    simpa [pin,c.property] using congrArg (fun z : Labels e × Plain m l => z.2 c.val) eq

omit [Fintype R] in
theorem Pull.local_card (p : Pull d e m l r) (k : R) :
    d k = e k + l * Fintype.card (Fiber r k) := by
  let f : State r e k l → Fin (2^(d k)) := fun a => p.equiv (pin k a) k
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      apply pin_inj k
      apply p.equiv.injective
      funext t
      by_cases eq : t = k
      · subst t; exact he
      apply p.locality
      · simp [pin,eq]
      intro c hr
      simp [pin,hr,eq]
    · intro y
      let Y := Function.update (fun _ => ⟨0,by positivity⟩ : Labels d) k y
      let z := p.equiv.symm Y
      let a : State r e k l := (z.1 k, fun c => z.2 c.val)
      refine ⟨a,?_⟩
      calc
        f a = p.equiv z k := p.locality _ _ k (by simp [pin,a]) (by
          intro c hr; simp [pin,hr,a])
        _ = y := by simp [z,Y]
  have eq := Fintype.card_congr (Equiv.ofBijective f hf)
  apply Nat.pow_right_injective (a := 2) (by decide)
  dsimp only
  rw [pow_add,pow_mul]
  simpa only [State,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun] using eq.symm

theorem Pull.charge_eq (p : Pull d e m l r) (x : R → ℝ) :
    (∑ k, (d k:ℝ)*x k) = (∑ k, (e k:ℝ)*x k) + (∑ c, (l:ℝ)*x (r c)) := by
  rw [← Fintype.sum_fiberwise r (fun c => (l:ℝ)*x (r c)),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [p.local_card k]
  have t (c : Fiber r k) : x (r c.val) = x k := congrArg x c.property
  simp only [Fiber] at *
  simp_rw [t]
  simp [Finset.sum_const]
  ring

end
end BorderRank.Tripod.Cycle
