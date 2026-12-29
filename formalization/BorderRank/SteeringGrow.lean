import BorderRank.SteeringMove

/-! Recover polynomial lengths using the auxiliary facing the output. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border
universe u
variable {F : Type u} [Field F] {a v w : Sizes} {H K J j k : ℕ} {o : Fin 3}

theorem carry_right {A B : Tensor F} (T : Tensor F) (h : Deg (copies J A) (copies j B)) :
    Deg (copies J (A.prod T)) (copies j (B.prod T)) :=
  (Deg.unassoc ..).trans ((h.keep T).trans (Deg.assoc ..))

theorem carry_cycle {A B : Tensor F} (h : Deg (copies J A) (copies j B)) :
    Deg (copies J A.cycle) (copies j B.cycle) :=
  ((diag_rot F J).keep A.cycle).trans (h.cycle.trans ((diag_unrot F j).keep B.cycle))

theorem grow_two (F : Type u) [Field F] [Infinite F] (hk : 0 < k)
    (ha : v 0+H ≤ k*a 0) (hb : v 1+K+H ≤ k*a 1) (w : Sizes) :
    Deg (copies k (station F a w 2 H K)) (station F v w 2 (H-2*k) K) := by
  let A := convolution F (a 0) (a 1)
  let B := convolution F (v 0) (v 1)
  have len : Deg (copies k (A.prod (aux F H K))) (B.prod (aux F (H-2*k) K)) :=
    (lengthen F hk ha hb).trans ((crop_conv F (by omega) (by omega)).keep _)
  have cardlen : Deg (copies k (A.prod (card F H K (w 0)))) (B.prod (card F (H-2*k) K (w 0))) := by
    apply (independently _ ((Deg.refl _).prod (Deg.swap ..))).trans
    apply (independently _ (Deg.unassoc ..)).trans
    apply (Deg.unassoc ..).trans
    apply (len.keep _).trans
    apply (Deg.assoc ..).trans
    exact (Deg.refl _).prod (Deg.swap ..)
  have pass : Deg (passive F H K w) (passive F (H-2*k) K w) :=
    (crop_card F (d:=0) (by omega : H-2*k+0 ≤ H) le_rfl).cycle.cycle.prod
      (crop_card F (d:=0) (by omega : H-2*k+0 ≤ H) le_rfl).cycle
  change Deg (copies k (A.prod ((card F H K (w 0)).prod (passive F H K w)))) _
  apply (independently _ (Deg.unassoc ..)).trans
  apply (Deg.unassoc ..).trans
  exact (cardlen.prod pass).trans (Deg.assoc ..)

def Slack (a v : Sizes) (o : Fin 3) (H K k : ℕ) :=
  ∀ i, i ≠ o → v i+K+H ≤ k*a i

theorem Slack.rotate (h : Slack a v o H K k) :
    Slack (rotate a) (rotate v) (back o) H K k := by
  intro i hi
  apply h (i+1)
  intro e
  subst o
  exact hi (by fin_cases i <;> rfl)

def Grow (F : Type u) [Field F] (a v w : Sizes) (o : Fin 3) (H K k : ℕ) :=
  Deg (copies k (station F a w o H K)) (station F v w o (H-2*k) K)

theorem Grow.unrotate (h : Grow F (rotate a) (rotate v) (rotate w) (back o) H K k) :
    Grow F a v w o H K k :=
  ((rotate_copies F a w o k H K).trans (h.trans (unrotate_station F v w o _ _))).cycle.cycle

theorem grow (F : Type u) [Field F] [Infinite F] (hk : 0 < k) (w : Sizes)
    (h : Slack a v o H K k) : Grow F a v w o H K k := by
  have last {a v : Sizes} (h : Slack a v 2 H K k) (w : Sizes) : Grow F a v w 2 H K k :=
    grow_two F hk (by have := h 0 (by decide); omega) (h 1 (by decide)) w
  fin_cases o
  · exact Grow.unrotate (last h.rotate _)
  · exact Grow.unrotate (Grow.unrotate (last h.rotate.rotate _))
  · exact last h _

theorem recover_length (F : Type u) [Field F] [Infinite F] (hk : 0 < k) (w : Sizes)
    (h : Slack a v o H K k) (J : ℕ) :
    Deg (copies J (station F a w o H K)) (copies (J/k) (station F v w o (H-2*k) K)) :=
  (groups _ (Nat.div_mul_le_self _ _)).trans (independently _ (grow F hk w h))

end BorderRank.Steering
