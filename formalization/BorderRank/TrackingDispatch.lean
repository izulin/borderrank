import BorderRank.TrackingExpense

/-! The stopping credit becomes the yield used in the packet bound. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace BorderRank.Tracking
open Real Steering
open scoped Classical
universe u
variable {γ α P Q H : ℝ} {D d N J a z : ℕ} {s : Terrain} {t : ℤ}
    {F : Type u} [Field F] {b : Fin N → ℕ} {w : Fin N → Sizes}

def yieldAt (s : Terrain) (D d : ℕ) (Q : ℝ) (t : ℤ) :=
  efficiency Q (2*d) * s.reward d (2*d) 0 origin t - 1/(D:ℝ)^2

theorem finalCost_ge (hp : 1 ≤ Q) (d : ℕ) : 1 ≤ finalCost Q d :=
  one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 2*Q) (one_le_exp_iff.mpr (by positivity))

theorem dispatch
    (e : Tape s.A D) (hN : N ≤ D) (time : 4*s.A.L ≤ D)
    (p : 1/2 < γ) (q : γ ≤ 1) (eq : s.g = direction p q)
    (hi : (γ-1/2)*s.k ≤ 2) (big : (d:ℝ) ≤ s.k)
    (hp : 1 ≤ Q) (thin : Frame.Shape.Thin F Q (1/2)) (hD : finalCost Q d ≤ D)
    (hc : CheapStart D (2*d) (finalCost Q d))
    (h : Invoice s t D P (orders F α J b (catalyst D) w))
    (fit : ∀ i, a ≤ 2^(J+i.val) * w i 1 ∧ a ≤ 2^(J+i.val) * w i 2 ∧
      z ≤ width α (2^(J+i.val)) * w i 0)
    (pool : D/2 ≤ P) (fee_bound : exp (P-10^18) ≤ H) :
    Nonempty (Journey F α J b (catalyst D) a z (yieldAt s D d (finalCost Q d) t) H) := by
  obtain ⟨l,y,base,plan,cost⟩ := h.deliver e hN p q eq hi big hp thin hD
  let G := supply s.A D P (finalCost Q d)
  have pd := e.pos
  have x₀ : 0 < (initial s.A D G (s.award d t) (2*d) 0 origin).H := by
    simp only [initial,state,height,Nat.zero_mul,Nat.mul_zero,Nat.sub_zero]
    positivity
  have v := s.A.bounded (2*d) 0 origin (s.bounded_award d t)
  obtain ⟨r,u⟩ := hc _ e time P pool
  refine ⟨⟨_,_,base,reserve D,256,readers D,countIn s.A D P,e.label_pos ..,
    (e.label_bound _ _ _ r).trans (by linarith only [fee_bound]),x₀,
    by unfold readers;positivity,?_,rfl,e.initial_wire _ _ _,w,fit,y,plan,?_,?_⟩⟩
  · simp [initial,state,channel]
  · exact sub_le_sub (e.first_payment (finalCost_pos hp d) P _ _ v.1) (cost.trans u)
  exact (sub_le_self _ (by positivity : 0 ≤ 1/(D:ℝ)^2)).trans
    ((mul_le_of_le_one_left v.1 (eff_small (finalCost_ge hp d) _)).trans v.2)

end BorderRank.Tracking
