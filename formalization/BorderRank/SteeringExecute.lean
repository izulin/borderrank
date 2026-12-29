import BorderRank.SteeringEarn

/-! A single transition with the continuation potential of the surviving
paths. All states use the same logarithmic offset X at a given move. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border Real
universe u
variable {F : Type u} [Field F] {D p J j l r H K : ℕ} {X Y c b g g' : ℝ}
    {s v : Sizes} {x : Position} {a : Move} {y : Bool → Position}
    {β : Type} {U : β → Tensor F} {G : β → ℝ} {z : Bool → β}

theorem charge_split (h : c ≤ exp (-(debit D))*((1-a.θ)*g+a.θ*g'))
    (h₁ : J*(exp (-(debit D))*(1-a.θ)) - (D:ℝ)^60 ≤ j)
    (h₂ : J*(exp (-(debit D))*a.θ) - (D:ℝ)^60 ≤ l)
    (hg : 0 ≤ g ∧ g ≤ b) (hg' : 0 ≤ g' ∧ g' ≤ b) :
    J*c ≤ j*g+l*g'+2*(D:ℝ)^60*b := by
  have t := show 0 ≤ (D:ℝ)^60 by positivity
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg J),
    mul_le_mul_of_nonneg_right h₁ hg.1,mul_le_mul_of_nonneg_right h₂ hg'.1,
    mul_le_mul_of_nonneg_left hg.2 t,mul_le_mul_of_nonneg_left hg'.2 t]

theorem exists_held {o t : Fin 3} (h : o ≠ t) :
    ∃ i, Move.active i t o := by
  simp_rw [active_iff]
  fin_cases o <;> fin_cases t <;> first | contradiction | decide

theorem ident (hd : 10 ≤ D) (hH : 10*D^30 ≤ H) (hY : Y ≤ X-debit D)
    (hv : ∀ i, s i = v i + if i=a.target then r else 0)
    (h : x.out = a.target) (hy : ∀ q, Follows a x q (y q))
    (hz : ∀ q, U (z q) = station F v (actual Y (y q)) (y q).out (H-4*D^30) (K+2*D^30))
    (hg : ∀ q, 0 ≤ G (z q) ∧ G (z q) ≤ b)
    (hc : c ≤ exp (-(debit D))*((1-a.θ)*G (z false)+a.θ*G (z true))) :
    Stock.convert (station F s (actual X x) x.out H K) U c G (2*(D:ℝ)^60*b) := by
  have h₀ := (hg false).1
  have h₁ := (hg true).1
  have hb := h₀.trans (hg false).2
  have hy' : ∃ q, c ≤ G (z q) := by
    have hu : exp (-(debit D)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (debit_bounds hd).1)
    have hl : 0 ≤ (1-a.θ)*G (z false)+a.θ*G (z true) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr a.hi.le) h₀) (mul_nonneg a.lo h₁)
    have hh := hc.trans (mul_le_of_le_one_left hl hu)
    rcases le_total (G (z false)) (G (z true)) with h'|h'
    · exact ⟨true,by linarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr a.hi.le)]⟩
    · exact ⟨false,by linarith [mul_le_mul_of_nonneg_left h' a.lo]⟩
  obtain ⟨q,hq⟩ := hy'
  apply Stock.unary _ (z q)
  intro m
  refine ⟨m,(mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity)),?_⟩
  have ho : (y q).out=x.out := by rw [(hy q).1]; simp [Move.advance,h]
  have hw (i) : actual Y (y q) i ≤ actual X x i :=
    (hy q).passive (hY.trans (sub_le_self _ (debit_bounds hd).1))
      (by rw [active_iff,h];simp)
  rw [hz,ho]
  exact (same_output F hH K m _ x.out (by rw [h];exact hv)).trans
    (independently _ (trim F _ (fun _ _ => le_rfl) hw))

theorem execute [Infinite F] (hd : 10 ≤ D) (hb : p+2 ≤ 4*D^6)
    (hH : 10*D^30 ≤ H) (hk : D^30*(H+(D^30)^2) ≤ K)
    (hs : ∀ i, 0 < s i) (hsize : (p+2)*r = size s)
    (hv : ∀ i, s i = v i + if i=a.target then r else 0)
    (hw : ∀ i, D^110 ≤ actual X x i)
    (hθ : a.θ = 1/((p:ℝ)+2)) (hY : Y ≤ X-debit D)
    (hy : ∀ q, Follows a x q (y q))
    (hz : ∀ q, U (z q) = station F v (actual Y (y q)) (y q).out (H-4*D^30) (K+2*D^30))
    (hg : ∀ q, 0 ≤ G (z q) ∧ G (z q) ≤ b)
    (hc : c ≤ exp (-(debit D))*((1-a.θ)*G (z false)+a.θ*G (z true))) :
    Stock.convert (station F s (actual X x) x.out H K) U c G (2*(D:ℝ)^60*b) := by
  by_cases ho : x.out = a.target
  · exact ident hd hH hY hv ho hy hz hg hc
  obtain ⟨i,hi⟩ := exists_held ho
  obtain ⟨h₀,h₁,_⟩ := (active_iff ..).mp hi
  have hp := Clock.probability hd hb
  have hw' := Clock.raw hd (hw i) hb
  have hl : 2/((D^30:ℕ):ℝ) < 1-a.θ := by rw [Nat.cast_pow,hθ]; linarith
  have hr : 1-a.θ < 1-2/((D^30:ℕ):ℝ) := by rw [Nat.cast_pow,hθ]; linarith
  have hP := hd.trans (Nat.le_self_pow (by decide : 30 ≠ 0) _)
  apply Stock.binary _ (z false) (z true)
  intro m
  obtain ⟨ν,ν',j,j',w,w',_,g,g',d⟩ :=
    split_others F h₀ h₁ ho (hs i) hv hsize hP hH hk hw' hl hr m
  rw [sub_sub_cancel] at g'
  have u := (hy false).earned hi hθ hY hd hb hw' (w:=w) (j:=j) (ν:=ν) (J:=m) g
  have u' := (hy true).earned hi hθ hY hd hb hw' (w:=w') (j:=j') (ν:=ν') (J:=m)
    (by simpa [rawGain,prob] using g')
  refine ⟨j,j',charge_split hc u.2 u'.2 (hg false) (hg true),?_⟩
  rw [hz,hz,(hy false).1,(hy true).1]
  exact d.trans ((independently _ (trim F _ (fun _ _ => le_rfl) u.1)).sum
    (independently _ (trim F _ (fun _ _ => le_rfl) u'.1)))

end BorderRank.Steering
