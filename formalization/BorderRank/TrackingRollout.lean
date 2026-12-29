import BorderRank.TrackingMachine

/-! Executing many stopping rules in parallel. Only the number of
states at a given step enters the rounding loss. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {F : Type u} [Field F] {N : ℕ} {g : Goal F N}
    {e : ℝ} {l l' t : List Node} {a : Node} {d d' b : ℕ}

theorem Action.bigger {p q : Node → Prop} (h : Action g a p e)
    (le : ∀ x, p x → q x) : Action g a q e := by
  cases h with
  | wait h => exact .wait (le _ h)
  | split h t => exact .split h (fun b => le _ (t b))
  | stop h u i v w z => exact .stop h u i v w z
  | renew h i j k u v w z x => exact .renew h i j k u v w z (le _ x)

inductive Rollout (g : Goal F N) (e : ℝ) : List Node → ℕ → Prop where
  | empty : Rollout g e [] 0
  | step {l t : List Node} {d : ℕ} : Rollout g e t d →
      (∀ x ∈ l, 0 < x.v → Action g x (fun b => b ∈ t) e) →
      Rollout g e l (d + (l.length+N))

namespace Rollout

theorem schedule (h : Rollout g e l d) (he : 0 ≤ e) :
    Schedule g l ((d:ℝ)*e) := by
  induction h with
  | empty => simpa using (Schedule.empty (g:=g))
  | @step l t d h act ih =>
    convert Schedule.step ih he act using 1
    push_cast;ring

theorem combine (h : Rollout g e l d) (k : Rollout g e l' d') :
    ∃ D, Rollout g e (l++l') D ∧ D ≤ d+d' := by
  induction h generalizing d' l' with
  | empty => exact ⟨_,by simpa,by omega⟩
  | @step l t d h act ih =>
    cases k with
    | empty =>
      exact ⟨d+(l.length+N),by rw [List.append_nil];exact .step h act,by omega⟩
    | @step l' t' d' k act' =>
      obtain ⟨u,a,b⟩ := ih k
      refine ⟨_,.step a ?_,by rw [List.length_append];omega⟩
      intro x hx pos
      rcases List.mem_append.mp hx with hx | hx
      · exact (act x hx pos).bigger (fun _ ht => List.mem_append_left _ ht)
      exact (act' x hx pos).bigger (fun _ ht => List.mem_append_right _ ht)

end Rollout

def Can (g : Goal F N) (e : ℝ) (l : List Node) (b : ℕ) :=
  ∃ t d, Rollout g e t d ∧ l ⊆ t ∧ d ≤ b

namespace Can

theorem empty : Can g e [] 0 := ⟨[],0,.empty,List.Subset.refl _,le_rfl⟩

theorem weaken (h : Can g e l d) (sub : l' ⊆ l) (le : d ≤ d') :
    Can g e l' d' := by
  obtain ⟨t,u,a,c,b⟩ := h
  exact ⟨t,u,a,List.Subset.trans sub c,b.trans le⟩

theorem step (h : Can g e t d) (next : ∀ x ∈ l, 0 < x.v → Action g x (fun z => z ∈ t) e)
    (le : d+(l.length+N) ≤ b) : Can g e l b := by
  obtain ⟨T,k,a,c,p⟩ := h
  exact ⟨l,_,.step a (fun x hx u => (next x hx u).bigger (fun _ hy => c hy)),
    List.Subset.refl _,by omega⟩

theorem append (h : Can g e l d) (k : Can g e l' d') :
    Can g e (l++l') (d+d') := by
  obtain ⟨t,u,a,c,p⟩ := h
  obtain ⟨t',u',a',c',p'⟩ := k
  obtain ⟨v,o,w⟩ := a.combine a'
  refine ⟨_,v,o,?_,by omega⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ (c hx)
  exact List.mem_append_right _ (c' hx)

theorem many {α : Type} (s : List α) (f : α → Node)
    (h : ∀ y ∈ s, Can g e [f y] d) : Can g e (s.map f) (s.length*d) := by
  induction s with
  | nil => simpa using (empty (g:=g) (e:=e))
  | cons y s ih =>
    have a := h y (by simp)
    have b := ih (fun z hz => h z (by simp [hz]))
    simpa [Nat.succ_mul,add_comm] using a.append b

end Can
end BorderRank.Tracking
