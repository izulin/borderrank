import BorderRank.TripodTree

/-!
# Appendix B. Compression of the copy index

We give the full statement on coordinate tensors. The external spectral
inputs are the contact inequalities and Li's semidirect sum inequality.
The proof uses the polynomial split from the thin multiplication library.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod
open Real
universe u
variable {K : Type u} [Field K] {h : Arms}

def labelFactor : ℝ := 4*exp 50 + 100
theorem labelFactor_pos : 0 < labelFactor := by unfold labelFactor; positivity
theorem labelFactor_ge : 1 ≤ labelFactor := by unfold labelFactor; linarith [exp_pos 50]

namespace Walk

theorem rank_start (K : Type u) [Field K] [Infinite K] (l : List Leg) :
    unitTensor K (l.length+2) ⊵ poly K (lengths l) 0 := by
  have m := len_pos l 0
  have e := len_sum l
  have eq : lengths l 1 + lengths l 2 - 1 ≤ l.length+2 := by omega
  have p := ((unitTensor.mono K eq).trans
    (ofThin_ranked (ThinMatmul.Border.convolution_rank K (lengths l 1) (lengths l 2)))).yz.xy
  have d : unitTensor K (l.length+2) ⊵ (unitTensor K (l.length+2)).yz.xy := by
    refine Deg.select id id id ?_
    intro i j k
    simp [unitTensor,Tensor.xy,Tensor.yz]
    split_ifs <;> grind
  exact d.trans p

theorem root_estimate_square [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i)
    (l : List Leg) (c : Leg → ℝ) :
    ∃ X Z : Tensor K, (∃ m : ℕ, 0 < m ∧ X = mm K m m m) ∧
      0 < s.f X ∧ Conv (l.length+2) X 1 Z ∧
      fixed h c l start * s.f X ≤ 2*s.f Z ∧
      center h Z = s.f X * cost h (roundCap c) := by
  let w : Size := fun _ => reserve l.length
  let b : Size := fun i => dim w i * roundCap c i
  let D := node K (lengths l) w start.o
  have pw : Positive w := fun _ => reserve_pos _
  have pb : Positive b := fun i => Nat.mul_pos (dim_pos pw i) (roundCap_pos c i)
  have rw : Ready l.length w := fun _ => dvd_refl _
  have rb : Ready l.length b := by
    intro i
    apply dvd_mul_of_dvd_left
    unfold dim
    split_ifs <;> exact dvd_mul_right _ _
  have fit : Fits c start (dim w) b := by intro i; simp [start,b]
  have bound := realize s li c l start pw pb rw rb fit
  have ca := cost_pos h (roundCap_pos c)
  have fx : 0 < s.f (wire K w) := s.mm_pos (pw 1) (pw 2) (pw 0)
  have cb : cost h b = s.f (wire K w) * cost h (roundCap c) := by
    rw [← wire_price s pw]
    exact cost_mul ..
  obtain ⟨m,hm⟩ := s.phi_half D b
  refine ⟨wire K w,D.image m,⟨reserve l.length,reserve_pos _,rfl⟩,fx,?_,?_,?_⟩
  · exact ((rank_start K l).right (wire K w)).trans ((show D ⊵ D.image m from
      (Deg.refl D).map m).trans (Deg.unone _))
  · apply le_trans _ hm
    unfold normalizedPhi at bound
    rw [cb,← div_div] at bound
    exact (le_div_iff₀ fx).mp (by simpa [div_mul_cancel₀ _ ca.ne'] using bound)
  · rw [← cb]
    unfold center
    rw [show Fintype.card (D.image m).shape.X = b 0 from Fintype.card_fin _,
      show Fintype.card (D.image m).shape.Y = b 1 from Fintype.card_fin _,
      show Fintype.card (D.image m).shape.Z = b 2 from Fintype.card_fin _]
    rfl

theorem root_estimate [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i)
    (l : List Leg) (c : Leg → ℝ) :
    ∃ X Z : Tensor K, 0 < s.f X ∧ Conv (l.length+2) X 1 Z ∧
      fixed h c l start * s.f X ≤ 2*s.f Z ∧
      center h Z = s.f X * cost h (roundCap c) := by
  obtain ⟨X,Z,_,w⟩ := root_estimate_square s li l c
  exact ⟨X,Z,w⟩

theorem cap_cost (h : Arms) {L : ℝ} (hl : 0 ≤ L) :
    cost h (roundCap (cap h L)) ≤ exp (L + 36 + 90*h.A*√L) := by
  refine (roundCap_cost h (cap_nonneg h hl)).trans (exp_le_exp.mpr ?_)
  linarith only [cap_price h L]

theorem result_gap (s : Contact K h) {X Z : Tensor K} {r : ℕ} (hr : 0 < r)
    (fx : 0 < s.f X) (fz : 0 < s.f Z)
    (lo : r*s.f X ≤ (4*exp 50)*s.f Z)
    (hi : center h Z = s.f X * cost h (roundCap (cap h (log r)))) :
    s.gap Z ≤ labelFactor * (1+h.A*√(log r)) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have cx := fz.trans_le (s.bound Z)
  have a := h.Apos
  have u := cap_cost h (Real.log_natCast_nonneg r)
  have b := mul_le_mul_of_nonneg_left u fx.le
  rw [← hi] at b
  have d := mul_le_mul_of_nonneg_left b hr'.le
  have p : center h Z / s.f Z ≤
      4 * exp 50 * exp (36 + 90*h.A*√(log r)) := by
    apply (div_le_iff₀ fz).mpr
    apply le_of_mul_le_mul_left _ hr'
    rw [show log r + 36 + 90*h.A*√(log r) =
        log r + (36 + 90*h.A*√(log r)) by ring,exp_add,exp_log hr'] at d
    linarith only [d,mul_le_mul_of_nonneg_right lo
      (show 0 ≤ (r:ℝ)*exp (36+90*h.A*√(log r)) by positivity)]
  have q := Real.log_le_log (div_pos cx fz) p
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_exp] at q
  unfold Contact.gap labelFactor
  linarith only [q,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    show 0 ≤ h.A * √(log r) by positivity,
    show 0 ≤ exp 50 * (1+h.A * √(log r)) by positivity]

/-- The auxiliary source is a matrix multiplication tensor, and the
output is an actual linear image of the polynomial multiplication. -/
theorem compress_square [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i) (n : ℕ) :
    ∃ X Z : Tensor K, (∃ m : ℕ, 0 < m ∧ X = mm K m m m) ∧
      0 < s.f X ∧ 0 < s.f Z ∧ Conv (n+2) X 1 Z ∧
      ((n:ℝ)+2)*s.f X ≤ labelFactor*s.f Z ∧
      s.gap Z ≤ labelFactor * (1+h.A*√(log ((n:ℝ)+2))) := by
  obtain ⟨l,hl,sel⟩ := select h n
  obtain ⟨X,Z,mat,fx,conv,p,q⟩ := root_estimate_square s li l (cap h (log ((n:ℝ)+2)))
  rw [hl] at conv
  have lo : ((n:ℝ)+2)*s.f X ≤ 4*exp 50*s.f Z := by
    have b := (mul_le_mul_of_nonneg_right sel fx.le).trans p
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at b
    linarith only [b]
  have fz : 0 < s.f Z := pos_of_mul_pos_right
    (lt_of_lt_of_le (show 0 < ((n:ℝ)+2)*s.f X by positivity) lo) (by positivity)
  refine ⟨X,Z,mat,fx,fz,conv,?_,?_⟩
  · unfold labelFactor
    linarith only [lo,fz]
  · have eg : ((n+2:ℕ):ℝ) = (n:ℝ)+2 := by push_cast; rfl
    rw [← eg] at lo q ⊢
    exact result_gap s (by omega) fx fz lo q

theorem compress [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i) (n : ℕ) :
    ∃ X Z : Tensor K, 0 < s.f X ∧ 0 < s.f Z ∧ Conv (n+2) X 1 Z ∧
      ((n:ℝ)+2)*s.f X ≤ labelFactor*s.f Z ∧
      s.gap Z ≤ labelFactor * (1+h.A*√(log ((n:ℝ)+2))) := by
  obtain ⟨X,Z,_,w⟩ := compress_square s li n
  exact ⟨X,Z,w⟩

end Walk

/-- Theorem 2.1(ii), with explicit absolute constants. -/
theorem labels_square [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i) :
    ∀ b : ℕ, 0 < b → ∃ X Z : Tensor K, (∃ m : ℕ, 0 < m ∧ X = mm K m m m) ∧
      0 < s.f X ∧ 0 < s.f Z ∧ Conv b X 1 Z ∧
      b*s.f X ≤ labelFactor*s.f Z ∧ s.gap Z ≤ labelFactor * (1+h.A*√(log b)) := by
  intro b hb
  by_cases e : b = 1
  · subst b
    let X := mm K 1 1 1
    have hx : 0 < s.f X := s.mm_pos (by decide) (by decide) (by decide)
    refine ⟨X,X,⟨1,by decide,rfl⟩,hx,hx,Deg.refl _,?_,?_⟩
    · simpa only [Nat.cast_one] using
        mul_le_mul_of_nonneg_right labelFactor_ge hx.le
    · rw [show s.gap X = 1 from s.mm_gap (by decide) (by decide) (by decide)]
      simpa using labelFactor_ge
  obtain ⟨n,rfl⟩ : ∃ n, b=n+2 := ⟨b-2,by omega⟩
  obtain ⟨X,Z,mat,x,z,c,l,g⟩ := Walk.compress_square s li n
  refine ⟨X,Z,mat,x,z,c,?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using l
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using g

theorem labels [Infinite K] (s : Contact K h) (li : ∀ i, s.Li i) :
    s.system.Labels h.A labelFactor := by
  intro b hb
  obtain ⟨X,Z,_,w⟩ := labels_square s li b hb
  exact ⟨X,Z,w⟩

end BorderRank.Tripod
