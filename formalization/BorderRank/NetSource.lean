import BorderRank.NetDelivery
import BorderRank.NetProduct

/-! Open inputs and outputs are computed locally at three inner
sites. Only the output indices then travel to the tips. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace BorderRank.Net
open OAI.LinearAlgebra.MatrixExponent Rectangle Real Finset Tripod Tripod.Cycle
open scoped Classical
variable {K : Type} [Field K] {I : Format} {L : ℕ}

theorem source_map (h : Arms) (v : Prices.Atlas K Twig) (X : Tensor K)
    (f : Maps K (batch (2^L) X).shape I) (x : Unit → ℝ) :
    ((names h (fun _ : Unit => L) x x).join (three I (positions h (x ()) (x ())))).cost v
      (array (single X f)) ≤ (three X.shape (positions h (x ()) (x ()))).cost v (flat X) := by
  let p := positions h (x ()) (x ())
  let D := (names h (fun _ : Unit => L) x x).join (three I p)
  have local' : Factors (three X.shape p) D (fun i j =>
      f.x i.2.1 (i.1.1 (),j.1) * f.y i.2.2.1 (i.1.2.1 (),j.2.1) *
      f.z i.2.2.2 (i.1.2.2 (),j.2.2)) := by
    apply Factors.mul
    · apply Factors.mul
      · refine Factors.loc (p 0) ?_
        intro a b c d e g
        obtain ⟨u,w⟩ := (Chart.visible ..).mp e
        rw [seeX w,seeX g,see0 u () rfl]
      refine Factors.loc (p 1) ?_
      intro a b c d e g
      obtain ⟨u,w⟩ := (Chart.visible ..).mp e
      rw [seeY w,seeY g,see1 u () rfl]
    refine Factors.loc (p 2) ?_
    intro a b c d e g
    obtain ⟨u,w⟩ := (Chart.visible ..).mp e
    rw [seeZ w,seeZ g,see2 u () rfl]
  apply local'.cost
  intro i
  simp only [flat,array,single,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem deliver_full (h : Arms) (x : ℝ) (ne : Nonempty (Triple I)) :
    deliver h I x x = (1-x)*formatPrice h I := by
  obtain ⟨a,b,c⟩ := ne
  have pa : (0:ℝ) < Fintype.card I.X := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  have pb : (0:ℝ) < Fintype.card I.Y := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨b⟩)
  have pc : (0:ℝ) < Fintype.card I.Z := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨c⟩)
  unfold deliver formatPrice logb
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow pa,log_rpow pb,log_rpow pc]
  ring

theorem empty_format (h : Arms) (ne : ¬Nonempty (Triple I)) : formatPrice h I = 0 := by
  by_cases a : Nonempty I.X
  · by_cases b : Nonempty I.Y
    · have z : IsEmpty I.Z := ⟨fun c => ne ⟨Classical.choice a,Classical.choice b,c⟩⟩
      simp [formatPrice,zero_rpow h.Zpos.ne',logb]
    have z : IsEmpty I.Y := not_nonempty_iff.mp b
    simp [formatPrice,zero_rpow h.Ypos.ne',logb]
  have z : IsEmpty I.X := not_nonempty_iff.mp a
  simp [formatPrice,zero_rpow h.Xpos.ne',logb]

theorem source (h : Arms) (v : Prices.Atlas K Twig) (hom : Twig.Homogeneous v)
    (s : Spectrum K)
    (match' : ∀ T, logb 2 (max 1 (s.f T)) = v.price (Twig.mark (Bridge.marks h)) (Bridge.tensor T))
    (X : Tensor K) (f : Maps K (batch (2^L) X).shape I) (x : Unit → ℝ) (hx : Inside x) :
    (bundle h (fun _ : Unit => L) I x x).cost v (array (single X f)) ≤
      x () * logb 2 (max 1 (s.f X)) + (1-x ())*formatPrice h I := by
  obtain ⟨px,qx⟩ := hx ()
  by_cases ne : Nonempty (Triple I)
  · have c := source_map h v X f x
    have scale : positions h (x ()) (x ()) =
        Twig.dilate (x ()) ∘ Twig.mark (Bridge.marks h) := by
      funext i
      simp [positions,Twig.mark,Twig.dilate,mul_comm]
    rw [cost_three,scale,hom _ _ px,← match',← scale] at c
    refine (deliver_right h v _ _ _ _ _ px qx px qx).trans ?_
    exact add_le_add c (deliver_full h _ ne).le
  have fz : Factors (Chart.one Twig.origin Unit) (bundle h (fun _ : Unit => L) I x x)
      (fun _ _ => (0:K)) := Factors.const 0
  have ec := fz.cost v (f:=fun _ => 0) (g:=array (single X f))
    (fun t => (ne ⟨t.2⟩).elim)
  rw [cost_one] at ec
  rw [empty_format h ne,mul_zero,add_zero]
  exact ec.trans (mul_nonneg px.le (Real.logb_nonneg (by norm_num) (le_max_left _ _)))

end BorderRank.Net
