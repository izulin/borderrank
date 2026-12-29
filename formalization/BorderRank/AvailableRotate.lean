import BorderRank.Available

/-! # Ordering the arms without restricting the tripod

Permuting the ordinary spectral functional pulls the escape estimate
back to the original order of the tensor legs. Both the center price
and the minimum of the three normalized coordinates are invariant. -/
noncomputable section
namespace BorderRank
open Tripod Real
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u
variable {K : Type u} [Field K] {h : Arms}

namespace Tripod.Arms
variable (g : Arms)

def rho := min g.t (min g.u g.v)

def swapXY : Arms where
  X := g.Y
  Y := g.X
  Z := g.Z
  Xpos := g.Ypos
  Ypos := g.Xpos
  Zpos := g.Zpos
  unit := by rw [← g.unit]; unfold G harmonic; ring

def swapYZ : Arms where
  X := g.X
  Y := g.Z
  Z := g.Y
  Xpos := g.Xpos
  Ypos := g.Zpos
  Zpos := g.Ypos
  unit := by rw [← g.unit]; unfold G harmonic; ring

theorem swapXY_A : g.swapXY.A = g.A := by
  change harmonic g.Y g.X g.Z = harmonic g.X g.Y g.Z
  unfold harmonic; ring

theorem swapYZ_A : g.swapYZ.A = g.A := by
  change harmonic g.X g.Z g.Y = harmonic g.X g.Y g.Z
  unfold harmonic; ring

theorem swapXY_t : g.swapXY.t = g.u := by rw [t,swapXY_A]; rfl
theorem swapXY_u : g.swapXY.u = g.t := by rw [u,swapXY_A]; rfl
theorem swapXY_v : g.swapXY.v = g.v := by rw [v,swapXY_A]; rfl
theorem swapYZ_t : g.swapYZ.t = g.t := by rw [t,swapYZ_A]; rfl
theorem swapYZ_u : g.swapYZ.u = g.v := by rw [u,swapYZ_A]; rfl
theorem swapYZ_v : g.swapYZ.v = g.u := by rw [v,swapYZ_A]; rfl

theorem swapXY_rho : g.swapXY.rho = g.rho := by
  rw [rho,swapXY_t,swapXY_u,swapXY_v,rho,min_left_comm]

theorem swapYZ_rho : g.swapYZ.rho = g.rho := by
  rw [rho,swapYZ_t,swapYZ_u,swapYZ_v,rho,min_comm g.v]

theorem A_le_rho : g.A ≤ g.rho := by
  refine le_min g.A_le_t (le_min ?_ ?_)
  · simpa only [swapXY_A,swapXY_t] using g.swapXY.A_le_t
  · simpa only [swapXY_A,swapXY_t,swapYZ_A,swapYZ_u] using g.swapYZ.swapXY.A_le_t

end Tripod.Arms

namespace Contact

omit [Field K] in
theorem swapXY_center (h : Arms) (T : Tensor K) :
    center h.swapXY T.xy = center h T := by
  unfold center
  rw [mul_comm (a:=(_ : ℝ)^h.swapXY.X)]
  rfl

omit [Field K] in
theorem swapYZ_center (h : Arms) (T : Tensor K) :
    center h.swapYZ T.yz = center h T := by
  unfold center
  rw [mul_right_comm (a:=(_ : ℝ)^h.swapYZ.X)]
  rfl

theorem wire_xy (s : Contact K h) (a b c : ℕ) :
    s.toSpectrum.xy.f (mm K a b c) = s.f (mm K c b a) :=
  le_antisymm (s.mono (Walk.mm_xy K a b c).fromDeg) (s.mono (Walk.mm_xy K a b c).toDeg)

theorem wire_yz (s : Contact K h) (a b c : ℕ) :
    s.toSpectrum.yz.f (mm K a b c) = s.f (mm K b a c) :=
  le_antisymm (s.mono (Walk.mm_yz K a b c).fromDeg) (s.mono (Walk.mm_yz K a b c).toDeg)

def fromXY (s : Contact K h.swapXY) : Contact K h where
  toSpectrum := s.toSpectrum.xy
  bound T := (s.bound T.xy).trans (swapXY_center h T).le
  xy n := by rw [wire_xy,s.xy,add_comm]; rfl
  yz n := by rw [wire_xy,s.xz]; rfl
  xz n := by rw [wire_xy,s.yz]; rfl

def fromYZ (s : Contact K h.swapYZ) : Contact K h where
  toSpectrum := s.toSpectrum.yz
  bound T := (s.bound T.yz).trans (swapYZ_center h T).le
  xy n := by rw [wire_yz,s.xz]; rfl
  yz n := by rw [wire_yz,s.yz,add_comm]; rfl
  xz n := by rw [wire_yz,s.xy]; rfl

end Contact

theorem batch_xy (n : ℕ) (T : Tensor K) : (batch n T).xy = batch n T.xy := by
  have e : (unitTensor K n).xy = unitTensor K n := by
    apply congrArg (Tensor.mk (unitTensor K n).shape)
    funext i j k; split_ifs <;> grind
  exact congrArg (fun W => W.prod T.xy) e

theorem batch_yz (n : ℕ) (T : Tensor K) : (batch n T).yz = batch n T.yz := by
  have e : (unitTensor K n).yz = unitTensor K n := by
    apply congrArg (Tensor.mk (unitTensor K n).shape)
    funext i j k; split_ifs <;> grind
  exact congrArg (fun W => W.prod T.yz) e

/-- Contact price with the escape inequality at its smallest normalized coordinate. -/
def Escapes (s : Contact K h) :=
  s.system.Escape h.A h.rho exponent escapeFactor

theorem Escapes.fromXY {s : Contact K h.swapXY} (e : Escapes s) : Escapes s.fromXY := by
  intro a X Y ha hx hy deg
  have d : Conv a X.xy 1 Y.xy := by
    unfold Conv; rw [← batch_xy,← batch_xy]; exact Deg.xy deg
  have f := e (X:=X.xy) (V:=Y.xy) ha hx hy d
  have q : s.system.gap Y.xy = s.fromXY.system.gap Y := by
    change 1 + log (center _ Y.xy / s.f Y.xy) = 1 + log (center _ Y / s.f Y.xy)
    rw [Contact.swapXY_center]
  rw [q,Arms.swapXY_A,Arms.swapXY_rho] at f
  exact f

theorem Escapes.fromYZ {s : Contact K h.swapYZ} (e : Escapes s) : Escapes s.fromYZ := by
  intro a X Y ha hx hy deg
  have d : Conv a X.yz 1 Y.yz := by
    unfold Conv; rw [← batch_yz,← batch_yz]; exact Deg.yz deg
  have f := e (X:=X.yz) (V:=Y.yz) ha hx hy d
  have q : s.system.gap Y.yz = s.fromYZ.system.gap Y := by
    change 1 + log (center _ Y.yz / s.f Y.yz) = 1 + log (center _ Y / s.f Y.yz)
    rw [Contact.swapYZ_center]
  rw [q,Arms.swapYZ_A,Arms.swapYZ_rho] at f
  exact f

theorem AtContacts.escape [Infinite K] (C : AtContacts K) (g : Arms) :
    ∃ s : Contact K g, Escapes s := by
  have first (h : Arms) (hu : h.t ≤ h.u) (hv : h.t ≤ h.v) :
      ∃ s : Contact K h, Escapes s := by
    obtain ⟨s,⟨site⟩,_⟩ := C h
    refine ⟨s,?_⟩
    rw [Escapes,Arms.rho,min_eq_left (le_min hu hv)]
    exact (atg_compression s (rectangular_exponent K) site s.semidirect hu hv).1
  have second (h : Arms) (hu : h.u ≤ h.t) (hv : h.u ≤ h.v) :
      ∃ s : Contact K h, Escapes s := by
    obtain ⟨s,he⟩ := first h.swapXY (by rwa [Arms.swapXY_t,Arms.swapXY_u])
      (by rwa [Arms.swapXY_t,Arms.swapXY_v])
    exact ⟨s.fromXY,he.fromXY⟩
  rcases le_total g.t g.u with a|a
  · rcases le_total g.t g.v with b|b
    · exact first g a b
    obtain ⟨s,e⟩ := second g.swapYZ (by rwa [Arms.swapYZ_u,Arms.swapYZ_t])
      (by rw [Arms.swapYZ_u,Arms.swapYZ_v]; exact b.trans a)
    exact ⟨s.fromYZ,e.fromYZ⟩
  rcases le_total g.u g.v with b|b
  · exact second g a b
  obtain ⟨s,e⟩ := second g.swapYZ (by rw [Arms.swapYZ_u,Arms.swapYZ_t]; exact b.trans a)
    (by rwa [Arms.swapYZ_u,Arms.swapYZ_v])
  exact ⟨s.fromYZ,e.fromYZ⟩

end BorderRank
