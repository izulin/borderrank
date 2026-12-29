import BorderRank.TripodMany
/-! Split the fresh scalar bits out of the indicated copies. Each output
coordinate sees only its own residual bits and assigned fresh bits. -/
noncomputable section
namespace BorderRank.Tripod.Cycle
set_option autoImplicit false
abbrev Copy (m : ℕ) := Fin m × Fin 21
abbrev Labels {R : Type} (d : R → ℕ) := ∀ r, Fin (2^(d r))
abbrev Plain (m l : ℕ) := Copy m → Fin (2^l)
structure Pull {R : Type} (d e : R → ℕ) (m l : ℕ) (slot : Copy m → R) where
  equiv : (Labels e × Plain m l) ≃ Labels d
  locality : ∀ x y r, x.1 r = y.1 r → (∀ a, slot a = r → x.2 a = y.2 a) →
    equiv x r = equiv y r

variable {R : Type} [DecidableEq R]

abbrev bundle (m : ℕ) (r : R) (k : R × Copy m) (l : ℕ) :=
  Fin (2 ^ (if k.1 = r then l else 0))

def pack (m l : ℕ) (r : R) (x : Plain m l) (k : R × Copy m) : bundle m r k l :=
  if h : k.1 = r then Fin.cast (by simp [h]) (x k.2)
  else ⟨0,by positivity⟩

def unpack (m l : ℕ) (r : R) (x : ∀ k, bundle m r k l) (i : Copy m) : Fin (2^l) :=
  Fin.cast (by simp) (x (r,i))

theorem pack_left (m l : ℕ) (r : R) (x : Plain m l) :
    unpack m l r (pack m l r x) = x := by
  funext a
  simp [unpack,pack]

theorem pack_right (m l : ℕ) (r : R) (x : ∀ k, bundle m r k l) :
    pack m l r (unpack m l r x) = x := by
  funext k
  obtain ⟨s,a⟩ := k
  by_cases hs : s = r
  · subst s
    apply Fin.ext
    simp [pack,unpack]
  apply Fin.ext
  have t := (x (s,a)).isLt
  simp [hs] at t
  rw [pack,dite_eq_right (by exact hs)]
  change 0 = (x (s,a)).val
  rw [t]
  rfl

theorem new_pull (m l n : ℕ) (f : Finset R) (r : R) (hr : r ∉ f) :
    Nonempty (Pull (fun k : R × Copy m => if k.1 ∈ insert r f then l+n else n)
      (fun k => if k.1 ∈ f then l+n else n) m l (fun c => (r,c))) := by
  let d := fun k : R × Copy m => if k.1 ∈ insert r f then l+n else n
  let e := fun k : R × Copy m => if k.1 ∈ f then l+n else n
  let z (k : R × Copy m) : (Fin (2^(e k)) × bundle m r k l) ≃ Fin (2^(d k)) :=
    Fintype.equivOfCardEq (by
      simp only [bundle,Fintype.card_prod,Fintype.card_fin,d,e,Finset.mem_insert]
      by_cases h : k.1 = r
      · simp [h,hr,pow_add,mul_comm]
      simp [h])
  let E : Labels e × Plain m l ≃ Labels d := {
    toFun := fun x k => z k (x.1 k,pack m l r x.2 k)
    invFun := fun y => ⟨fun k => ((z k).symm (y k)).1, unpack m l r (fun k => ((z k).symm (y k)).2)⟩
    left_inv := by
      intro x
      simp [pack_left]
    right_inv := by
      intro y
      funext k
      simp [pack_right] }
  refine ⟨⟨E,?_⟩⟩
  intro x y k hx ht
  change z k (_,pack m l r x.2 k) = z k (_,pack m l r y.2 k)
  rw [hx]
  by_cases h : k.1 = r
  · simp [pack,h,ht k.2 (by exact Prod.ext h.symm rfl)]
  simp [pack,h]

end BorderRank.Tripod.Cycle
