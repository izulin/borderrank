import BorderRank.DensityAverage

/-!
# Attainment and use of the best batch

Here w is ω log 2. The index j has P_j = exp(w j) scalar positions
at the asymptotic rate. Both parts of Appendix D use actual minimizers
among the positive integral batch sizes at most P_j.
-/

namespace BorderRank.Density
open Finset Filter
open scoped Classical
noncomputable section

variable {w A B c C : ℝ} {H : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

def BestBatch (w : ℝ) (H : ℕ → ℕ → ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    IsLeast {x | ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ Real.exp (w*j) ∧ x = H j r} (b j)

theorem bestBatch_exists (hw : 0 ≤ w) (H : ℕ → ℕ → ℝ) : ∃ b, BestBatch w H b := by
  have hp (j : ℕ) : (Icc 1 ⌊Real.exp (w*j)⌋₊).Nonempty := by
    exact ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by
      rw [Nat.cast_one, Real.one_le_exp_iff]
      positivity)⟩⟩
  choose q hq hmin using fun j => exists_min_image _ (H j) (hp j)
  refine ⟨fun j => H j (q j), fun j _ => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hq j)
  refine ⟨⟨q j,h₁,le_trans (Nat.cast_le.mpr h₂) (Nat.floor_le (by positivity)),rfl⟩,?_⟩
  rintro x ⟨r,hr,hcap,rfl⟩
  exact hmin j r (mem_Icc.mpr ⟨hr,Nat.le_floor hcap⟩)

theorem BestBatch.bounds (h : BestBatch w H b) (hw : 0 ≤ w)
    (hh : ∀ j r : ℕ, 1 ≤ j → 1 ≤ r → 1 ≤ H j r) (j : ℕ) (hj : 1 ≤ j) :
    1 ≤ b j ∧ b j ≤ H j 1 := by
  obtain ⟨r,hr,_,heq⟩ := (h j hj).1
  exact ⟨heq.symm ▸ hh j r hj hr, (h j hj).2 ⟨1,le_rfl,by
    rw [Nat.cast_one,Real.one_le_exp_iff]
    positivity,rfl⟩⟩

theorem BestBatch.halfCost (h : BestBatch w H b) (hw : 0 ≤ w)
    (hh : ∀ j r : ℕ, 1 ≤ j → 1 ≤ r → 1 ≤ H j r) (hsub : BatchCost w 1 H) :
    HalfCost (fun j => H j 1) b (Real.exp w) := by
  intro i hi
  have hp (j : ℕ) (hj : 1 ≤ j) (hji : j ≤ i+1) :
      H (j+i) 1 ≤ (H i 1 + Real.exp w) * b j := by
    obtain ⟨r,hr,hcap,heq⟩ := (h j hj).1
    have hshift : (r:ℝ) / ((1:ℕ) * Real.exp (w*i)) ≤ Real.exp w := by
      rw [Nat.cast_one, one_mul, div_le_iff₀ (by positivity), ← Real.exp_add]
      apply hcap.trans
      rw [Real.exp_le_exp]
      have hji' : (j:ℝ) ≤ i+1 := by exact_mod_cast hji
      nlinarith
    rw [heq]
    exact (hsub i j r hi hj hr).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right hshift _) (zero_le_one.trans (hh j r hj hr)))
  exact ⟨by simpa only [two_mul] using hp i hi (by omega),
         by simpa only [show 2*i+1 = i+1+i by omega] using hp (i+1) (by omega) le_rfl⟩

/-- The input to part (i) is the conversion at actual single-product rank.
Only the prefix [1,m] of the full interval theorem is needed. -/
theorem BestBatch.meanMoment (h : BestBatch w H b) (hw : 0 ≤ w)
    {a : ℕ → ℕ} (ha : ∀ m : ℕ, 1 ≤ m → Real.exp (w*m) ≤ a m)
    (ht : ∀ m : ℕ, 1 ≤ m → ∃ E : ℕ → ℝ,
      (∀ j r : ℕ, 1 ≤ j → 1 ≤ r → reciprocal 1 (a m) H j r ≤ E j) ∧
        ∑ j ∈ Icc 1 m, E j ≤ C * H m 1 ^ 2 * Real.log (2 + m)) :
    MeanMoment (fun j => H j 1) b C := by
  intro m hm
  obtain ⟨E,hE,hM⟩ := ht m hm
  apply le_trans _ hM
  apply sum_le_sum
  intro j hj
  obtain ⟨hj,hjm⟩ := mem_Icc.mp hj
  obtain ⟨r,hr,hcap,heq⟩ := (h j hj).1
  have hle : (r:ℝ) ≤ a m := hcap.trans ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjm) hw)).trans (ha m hm))
  have hp : (0:ℝ) < a m := (Real.exp_pos _).trans_le (ha m hm)
  have he : excess r (a m) = 0 := max_eq_left (Real.log_nonpos (by positivity)
    ((div_le_one hp).mpr hle))
  simpa [heq,reciprocal,he] using hE j r hj hr

/-- The first lower bound of Theorem 1.2 using only the single-square
moment and the individual lower and upper bounds, plus substitution. -/
theorem BestBatch.universal (h : BestBatch w H b) (hw : 0 ≤ w)
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hc' : c ≤ 1/2) (hC : 0 ≤ C)
    (hh : ∀ j r : ℕ, 1 ≤ j → 1 ≤ r → 1 ≤ H j r)
    (hs : ∀ j : ℕ, 1 ≤ j → (j:ℝ)^c ≤ A*H j 1)
    (hu : ∀ j : ℕ, 1 ≤ j → H j 1 ≤ B*Real.sqrt j)
    (hsub : BatchCost w 1 H)
    (hsum : Moment (fun j => 1 / H j 1 ^ 2) C)
    {x : ℝ} (hx : x < Real.sqrt 2) :
    ∀ᶠ m : ℕ in atTop, x ≤ mean b m :=
  universal_mean hA hB (Real.exp_pos w).le hc hc' hC
    (fun j hj => (h.bounds hw hh j hj).1) (fun j hj => hh j 1 hj le_rfl)
    hs (fun j hj => (h.bounds hw hh j hj).2.trans (hu j hj))
    (h.halfCost hw hh hsub) hsum hx

end
end BorderRank.Density
