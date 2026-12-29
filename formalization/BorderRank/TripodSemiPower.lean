import BorderRank.TripodSemidirect

/-! # Removing the finite untwisting loss

For the n-th power of a two-term semidirect sum there are only n+1
prices among all words, so grouping words by price costs at most n+1. -/
noncomputable section
namespace BorderRank.Tripod.Semidirect
open Finset Real Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u
variable {K : Type u} [Field K] {ι κ : Type} {P Q : Tensor K} {B : ι → Tensor K}
  {C : κ → Tensor K} {w : ℝ}

def Rows.restrict (e : Rows P B) (S : Finset ι) : Rows P (fun i : S => B i.val) where
  x i := e.x i.val
  y i := e.y i.val
  z i := e.z i.val
  block i := e.block i.val
  apart i j h := e.apart i.val j.val (fun eq => h (Subtype.ext eq))

def Rows.prod (e : Rows P B) (f : Rows Q C) :
    Rows (P.prod Q) (fun i : ι × κ => (B i.1).prod (C i.2)) where
  x i a := (e.x i.1 a.1, f.x i.2 a.2)
  y i b := (e.y i.1 b.1, f.y i.2 b.2)
  z i c := (e.z i.1 c.1, f.z i.2 c.2)
  block i a b c := by simp only [e.block,f.block]
  apart i j h a b c := by
    by_cases hi : i.1=j.1
    · have hj : i.2 ≠ j.2 := fun x => h (Prod.ext hi x)
      simp only [f.apart i.2 j.2 hj,mul_zero]
    simp only [e.apart i.1 j.1 hi,zero_mul]

def bulk (s : Spectrum K) (w : ℝ) (A : Tensor K) := s.f A ^ (1/w)

theorem bulk_mul (s : Spectrum K) (A D : Tensor K) :
    bulk s w (A.prod D) = bulk s w A * bulk s w D := by
  rw [bulk,s.mul,Real.mul_rpow (s.nonneg A) (s.nonneg D)]
  rfl

theorem uniform [Infinite K] (s : Spectrum K) (hw : 0 < w)
    (wire_cost : ∀ n, s.f (wire K n) = (n:ℝ)^w)
    (e : Rows P B) (S : Finset ι) (v : ℝ) (eq : ∀ i ∈ S, s.f (B i) = v) :
    ∑ i ∈ S, bulk s w (B i) ≤ (3:ℝ)^(1/w) * bulk s w P := by
  rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · rw [sum_empty,bulk]
    have h := s.nonneg P
    positivity
  have hv := (s.nonneg _).trans_eq (eq i hi)
  have h := untwist_bound s (e.restrict S)
  simp only [wire_cost,size,Fintype.card_coe,eq _ (Subtype.property _),sum_const,
    card_univ,nsmul_eq_mul] at h
  have hS : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have folded : (S.card:ℝ)^w * v ≤ 3*s.f P := by
    apply le_of_mul_le_mul_left _ hS
    linarith only [h]
  have res := rpow_le_rpow (mul_nonneg (rpow_nonneg hS.le w) hv) folded
    (by positivity : 0 ≤ 1/w)
  rw [Real.mul_rpow (rpow_nonneg hS.le _) hv,← rpow_mul hS.le,
      mul_one_div_cancel hw.ne',rpow_one,Real.mul_rpow (by norm_num) (s.nonneg P)] at res
  apply le_trans _ res
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_congr rfl (fun j hj => by rw [bulk,eq j hj])).le

theorem grouped [Infinite K] [Fintype ι] [Fintype κ] (s : Spectrum K) (hw : 0 < w)
    (wire_cost : ∀ n, s.f (wire K n) = (n:ℝ)^w)
    (e : Rows P B) (mark : ι → κ) (v : κ → ℝ) (eq : ∀ i, s.f (B i) = v (mark i)) :
    ∑ i, bulk s w (B i) ≤ (Fintype.card κ:ℝ) * ((3:ℝ)^(1/w) * bulk s w P) := by
  rw [← sum_fiberwise univ mark,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j _
  apply uniform s hw wire_cost e _ (v j)
  intro i hi
  rw [eq,(mem_filter.mp hi).2]

theorem words (s : Spectrum K) {B : Bool → Tensor K} (e : Rows P B) (w : ℝ) (n : ℕ) :
    ∃ (Q : Tensor K) (ι : Type) (_ : Fintype ι) (C : ι → Tensor K)
      (mark : ι → Fin (n+1)), Nonempty (Rows Q C) ∧
      s.f Q = s.f P^n ∧
      (∀ i, s.f (C i) = s.f (B true)^(mark i).val * s.f (B false)^(n-(mark i).val)) ∧
      (∑ i, bulk s w (C i)) = (bulk s w (B true) + bulk s w (B false))^n := by
  induction n with
  | zero =>
    let T := unitTensor K 1
    let r : Rows T (fun _ : Unit => T) :=
      ⟨fun _ => id,fun _ => id,fun _ => id,fun _ _ _ _ => rfl,
        fun i j h => False.elim (h (Subsingleton.elim i j))⟩
    exact ⟨T,Unit,inferInstance,_,fun _ => 0,⟨r⟩,by simp [T,s.diag],
      by simp [T,s.diag],by simp [T,bulk,s.diag]⟩
  | succ n ih =>
    obtain ⟨Q,I,fi,C,c,⟨f⟩,hp,hc,hs⟩ := ih
    let k : Bool × I → Fin (n+1+1) := fun i =>
      if i.1 then (c i.2).succ else (c i.2).castSucc
    refine ⟨_,_,inferInstance,_,k,⟨e.prod f⟩,?_,?_,?_⟩
    · rw [s.mul,hp,pow_succ']
    · rintro ⟨b,i⟩
      rw [s.mul,hc]
      cases b
      · have hi : n+1-(c i).val = n-(c i).val+1 := by omega
        simp only [k,Bool.false_eq_true,ite_false,Fin.val_castSucc,hi,pow_succ]
        ring
      simp only [k,ite_true,Fin.val_succ,Nat.add_sub_add_right,pow_succ]
      ring
    rw [Fintype.sum_prod_type,Fintype.sum_bool,pow_succ',← hs]
    simp_rw [bulk_mul,← Finset.mul_sum]
    ring

theorem compare {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x^n ≤ (n+1:ℝ)*(c*y^n)) : x ≤ y := by
  by_contra! hxy
  obtain ⟨b,hl,hu⟩ := exists_between hxy
  have hb := hy.trans_lt hl
  have hr := (one_lt_div hb).mpr hu
  have hg := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have lim := hg.mul_const (2*c)
  rw [zero_mul] at lim
  obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (lim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))).exists
  change (n:ℝ)^1 / (x/b)^n * (2*c) < 1 at ht
  rw [pow_one,div_pow,div_div_eq_mul_div,div_mul_eq_mul_div,
    div_lt_iff₀ (pow_pos (hb.trans hu) _),one_mul] at ht
  apply (h n).not_gt
  calc
    _ ≤ (2*n:ℝ)*(c*b^n) := by
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      gcongr
      all_goals linarith
    _ = (n:ℝ)*b^n*(2*c) := by ring
    _ < _ := ht

theorem binary [Infinite K] (s : Spectrum K) (hw : 0 < w)
    (wire_cost : ∀ n, s.f (wire K n) = (n:ℝ)^w)
    {B : Bool → Tensor K} (e : Rows P B) :
    bulk s w (B true) + bulk s w (B false) ≤ bulk s w P := by
  apply compare (c:=(3:ℝ)^(1/w)) (rpow_nonneg (s.nonneg P) _) (by positivity)
  intro n
  obtain ⟨Q,I,fi,C,c,⟨f⟩,hp,hc,hs⟩ := words s e w n
  let v (i : Fin (n+1)) := s.f (B true)^i.val * s.f (B false)^(n-i.val)
  have g := grouped s hw wire_cost f c v hc
  have hq : bulk s w Q = bulk s w P^n := by
    rw [bulk,hp,bulk,← Real.rpow_natCast_mul (s.nonneg _),
      mul_comm (n:ℝ),Real.rpow_mul_natCast (s.nonneg _)]
  rw [hs,hq,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at g
  exact g

end BorderRank.Tripod.Semidirect
