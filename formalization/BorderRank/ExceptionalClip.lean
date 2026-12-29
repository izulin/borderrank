import BorderRank.ExceptionalPacking

/-! # Clipping and summing the planar heat kernels -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace BorderRank.Exceptional.Planar
open Tripod Tripod.Walk Tripod.Capped Steering GoodPath Real Finset Stop
variable {k a n : ℕ} {c U R t s u b d : ℝ} {H : Arms} {w : ℝ × ℝ} {q : Triple}
    {y : Position} {I : Type} {S : Finset I} {v : I → ℝ × ℝ} {l : I → ℕ}

def clip (k : ℕ) (t d : ℝ) :=
  if poly k^6400 ≤ t then max 0 (kernel (poly k) t d - exp (-(poly k^2))) else 0

theorem clip_pos (k : ℕ) (t d : ℝ) : 0 ≤ clip k t d := by
  unfold clip
  split
  · exact le_max_left ..
  exact le_rfl

theorem clip_active (h : 0 < clip k t d) :
    poly k^6400 ≤ t ∧ d ≤ poly k^2*t ∧
      clip k t d = kernel (poly k) t d - exp (-(poly k^2)) := by
  have hp := poly_pos k
  unfold clip at h ⊢
  split at h
  next ht =>
    rw [ite_eq_left ht]
    have hd : exp (-(poly k^2)) < kernel (poly k) t d :=
      sub_pos.mp ((lt_max_iff.mp h).resolve_left (by simp))
    have ht' : 1 ≤ t := (one_le_pow₀ (poly_ge k)).trans ht
    have p : 0 < t := zero_lt_one.trans_le ht'
    have hb := exp_lt_exp.mp (hd.trans_le ((kernel_le hp ht' d).trans
      (div_le_self (exp_pos _).le ht')))
    refine ⟨ht,?_,max_eq_right (sub_pos.mpr hd).le⟩
    linarith only [(lt_div_iff₀ p).mp hb]
  exact False.elim (lt_irrefl _ h)

theorem clip_le (hd : 0 ≤ d) (hs : 0 < s) (ht : s ≤ t) : clip k t d ≤ 1/s := by
  rcases (clip_pos k t d).eq_or_lt with e|h
  · rw [← e];positivity
  obtain ⟨hl,_,e⟩ := clip_active h
  rw [e]
  exact (sub_le_self _ (exp_pos _).le).trans
    ((kernel_one (poly_pos _) ((one_le_pow₀ (poly_ge k)).trans hl) hd).trans
      (one_div_le_one_div_of_le hs ht))

def moment (k : ℕ) (H : Arms) (q x : Triple) (u : ℝ) (y : Position) :=
  clip k (need k H q x-u) (radial (z H) (lag H q x y))

def sum (k : ℕ) (H : Arms) (q : Triple) (S : Finset I) (v : I → ℝ × ℝ)
    (l : I → ℕ) (u : ℝ) (y : Position) :=
  ∑ i ∈ S, moment k H q (logs (v i) (l i)) u y

theorem localize (f : Regular (poly k) (z H)) (ht : 0 < s) {x : Triple}
    (h : need k H q x-u ∈ Set.Icc s (2*s)) (p : 0 < moment k H q x u y) :
    Stop.Local k H q u s y x := by
  let L := lag H q x y
  have r : radial (z H) L ≤ poly k^2*(need k H q x-u) := (clip_active p).2.1
  refine ⟨h,?_⟩
  apply le_of_sq_le_sq _ (by have := poly_pos k; positivity)
  rw [mul_pow,sq_sqrt ht.le]
  linarith only [r,f.radial_lower L,mul_le_mul_of_nonneg_left h.2 (sq_nonneg (poly k)),
    mul_pos (sq_pos_of_pos (poly_pos k)) ht]

theorem bin_mass (f : Cloud k a R c U H w t S v l) (hs : 1 ≤ s) (hu : s ≤ M k)
    {A : Finset I} (sub : A ⊆ S)
    (ok : ∀ i ∈ A, need k H q (logs (v i) (l i))-u ∈ Set.Icc s (2*s)) :
    sum k H q A v l u y ≤ poly k^6 := by
  let Q (i : I) := moment k H q (logs (v i) (l i)) u y
  let D := A.filter (fun i => 0 < Q i)
  have p : 0 < s := zero_lt_one.trans_le hs
  have nn (i : I) : 0 ≤ Q i := clip_pos ..
  have he : (∑ i ∈ D, Q i) = sum k H q A v l u y :=
    sum_filter_of_ne (fun i _ hi => lt_of_le_of_ne (nn i) (Ne.symm hi))
  have hc : (D.card:ℝ) ≤ poly k^6*s := by
    apply f.counts ((filter_subset _ A).trans sub) hs hu
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact localize f.toWindow.regular p (ok i hi) hp
  rw [← he]
  have le (i) (hi : i ∈ D) : Q i ≤ 1/s :=
    clip_le (f.toWindow.regular.nonneg _) p (ok i (mem_filter.mp hi).1).1
  apply (sum_le_sum le).trans
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ p]
  exact hc

theorem all_mass (f : Cloud k a R c U H w t S v l)
    {A : Finset I} (sub : A ⊆ S) (hn : n ≤ k)
    (ok : ∀ i ∈ A, need k H q (logs (v i) (l i))-u ≤ M n) :
    sum k H q A v l u y ≤ (n:ℝ)*poly k^6 := by
  induction n generalizing A with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sum]
    apply sum_nonpos
    intro i hi
    by_contra! h
    have he := (clip_active h).1
    have hh : need k H q (logs (v i) (l i))-u ≤ 1 := by simpa [M] using ok i hi
    linarith only [he,hh,pmono1 k (by decide : (6400:ℕ) ≠ 0),f.room.big]
  | succ n ih =>
    let P (i : I) := need k H q (logs (v i) (l i))-u ≤ M n
    have low := ih ((filter_subset P A).trans sub) (by omega)
      (fun i hi => (mem_filter.mp hi).2)
    have high : sum k H q (A.filter (fun i => ¬P i)) v l u y ≤ poly k^6 := by
      apply bin_mass f (M_ge n) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show n ≤ k by omega)) ((filter_subset _ A).trans sub)
      intro i hi
      obtain ⟨hi,hni⟩ := mem_filter.mp hi
      refine ⟨(lt_of_not_ge hni).le,?_⟩
      simpa only [M,pow_succ'] using ok i hi
    unfold sum at low high ⊢
    rw [← sum_filter_add_sum_filter_not A P,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add low high

theorem cap (f : Cloud k a R c U H w t S v l) (hu : 0 ≤ u) (y : Position) :
    sum k H (target (start k a w) t) S v l u y ≤ poly k^7 := by
  have h : (k:ℝ)*poly k^6 ≤ poly k^7 := by
    rw [pow_succ' (poly k) 6]
    exact mul_le_mul_of_nonneg_right (by unfold poly;linarith : (k:ℝ) ≤ poly k) (pow_pos (poly_pos k) _).le
  apply le_trans _ h
  apply all_mass f (Subset.refl _) le_rfl
  intro i hi
  have e := f.toWindow.needs (f.ok i hi).2.2 (f.ok i hi).2.1
  exact (sub_le_self _ hu).trans (e.2.trans (all_time f.room.toLarge))

end BorderRank.Exceptional.Planar
