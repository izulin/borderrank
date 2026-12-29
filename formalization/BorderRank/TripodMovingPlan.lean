import BorderRank.TripodMovingReplacement

/-! # The simultaneous estimates in Appendix J
All parameters are explicit except the number of blocks required by
the ordinary-rank exponent input. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace BorderRank.Tripod.Moving
open Real
universe u
variable {K : Type u} [Field K] {h : Arms} {x y z w : ℝ}

namespace Tuned
variable (p : Tuned h x y w)
include p

theorem low {B j f₁ f₂ : ℝ} (pb : 0 ≤ B) (lg : 4 ≤ B*gap)
    (jl : 999500*(B*gap) ≤ j)
    (hl : w-1.01*gap ≤ f₁) (hp : B*(w-998004*gap) ≤ f₂) :
    B*1000*(w+gap/4)+(h.Y+h.Z)*j+log 2 ≤ j+(B*1000-B)*f₁+f₂ := by
  have pj : 0 ≤ j := by linarith only [jl,lg]
  have hs := mul_le_mul_of_nonneg_right p.short pj
  unfold e at hs
  linarith only [lg,jl,hp,log_two.2,hs,mul_le_mul_of_nonneg_left hl pb]

theorem high {B D j r X YZ : ℝ}
    (hw : 1 ≤ w) (hr : w ≤ r)
    (pb : 0 ≤ B) (pd : 0 ≤ D) (dm : D ≤ B) (de : D = 3*B/1000)
    (pj : 0 ≤ j) (ju : j ≤ 999501*(B*gap))
    (hu : h.X*w+YZ ≤ w) (hp : X ≤ B*(w-1000000*gap)) :
    (1+1/16000*h.X+h.Y+h.Z)*j +
      D*G (h.X*(1/16000)) h.Y h.Z*r + (B-D)*(1/16000)*r + (B*1000-B)*r +
      (1-1/16000)*h.X*X + (1-1/16000)*(B-D)*YZ ≤ B*1000*r := by
  have hf : 0 ≤ B*gap := mul_nonneg pb gap_pos.le
  have ht : 1+1/16000*h.X+h.Y+h.Z ≤ 1.000063 := by
    have h₁ := p.short
    unfold e at h₁
    linarith only [h₁,h.X_lt]
  have h₁ := mul_le_mul_of_nonneg_left (p.marked hw hr) pd
  have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr dm)
  have h₃ := mul_le_mul_of_nonneg_left hp h.Xpos.le
  have h₄ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr dm)
  have h₅ := mul_le_mul_of_nonneg_right p.main hf
  unfold e at h₅
  linarith only [hf,h₁,h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_right ht pj,
    ju,congrArg (fun t : ℝ => t*gap) de]

end Tuned

theorem plan_exists (G : Geometry K) {U V N R : ℕ}
    (hu : 0 < U) (hv : 0 < V) (hn : 0 < N) (hr : 0 < R)
    (ex : x = log U) (ey : y = log V) (ez : z = log N) (ew : w = x+y)
    (hw : 1 ≤ w) (hy : √w ≤ y) (hx : y ≤ x)
    (hz : x*y/w-gap*y/√w ≤ z) (hz' : z ≤ x*y/w) (hR : w ≤ log R) :
    ∃ h : Arms, Nonempty (Plan (G.point h) (mm K U V N) R (w+gap/4)) := by
  obtain ⟨h,p⟩ := tune ew hw hy hx
  let s := G.point h
  obtain ⟨B,pb,hb,lg,P,ep,pp,lp,xp⟩ := p.replacement s G.rank hw hr hR
  obtain ⟨J,pj,jl,ju⟩ := names lg
  obtain ⟨D,dm,de,ha⟩ := marking pj ju hb
  obtain ⟨tl,tu⟩ := p.price_bounds ew hw hz hz'
  refine ⟨h,⟨⟨1000,B,J,D,by decide,pj,pb,dm,?_,P,ep,pp,1/16000,by norm_num,by norm_num,?_,?_⟩⟩⟩
  · simp only [Nat.cast_ofNat]
    exact ha
  · rw [contact_formula (G.point h) hu hv hn,← ex,← ey,← ez,← ew]
    push_cast
    apply p.low (by positivity) lg jl _ lp
    linarith only [tl]
  · have cy : log (Fintype.card (mm K U V N).shape.Y) = y+z := by
      rw [show Fintype.card (mm K U V N).shape.Y = V*N by
        change Fintype.card (Fin V × Fin N) = V*N;simp,Nat.cast_mul,
        log_mul (by positivity) (by positivity),ey,ez]
    have cz : log (Fintype.card (mm K U V N).shape.Z) = x+z := by
      rw [show Fintype.card (mm K U V N).shape.Z = U*N by
        change Fintype.card (Fin U × Fin N) = U*N;simp,Nat.cast_mul,
        log_mul (by positivity) (by positivity),ex,ez]
    rw [cy,cz]
    push_cast
    exact p.high hw hR (by positivity) (by positivity) (by exact_mod_cast dm) de
      (log_natCast_nonneg J) ju (by linarith only [tu]) xp

end BorderRank.Tripod.Moving
