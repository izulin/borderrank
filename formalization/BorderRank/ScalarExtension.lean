import BorderRank.Lower

/-! Base change of exact formulas. Take L to be the field in which
the geometric border rank is evaluated, for instance an algebraic
closure of the input field. The input field need not be infinite. -/
namespace BorderRank
open scoped Classical
noncomputable section
set_option autoImplicit false
universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]

def Tensor.over (A : Tensor K) (e : K →+* L) : Tensor L :=
  ⟨A.shape,fun i j k => e (A.val i j k)⟩

def Maps.over {I J : Format} (f : Maps K I J) (e : K →+* L) : Maps L I J :=
  ⟨fun i j => e (f.x i j),fun i j => e (f.y i j),fun i j => e (f.z i j)⟩

theorem exact_over (A : Tensor K) (e : K →+* L) {r : ℕ} (p : Tripod.Exact A r) :
    Tripod.Exact (A.over e) r := by
  obtain ⟨f,t⟩ := p
  refine ⟨f.over e, ?_⟩
  funext i j k
  change _ = e (A.val i j k)
  rw [← t]
  simp [Maps.act,Maps.over,unitTensor,apply_ite e]

theorem rank_over (A : Tensor K) (e : K →+* L) : rank (A.over e) ≤ rank A :=
  rank_le (exact_over A e (Nat.find_spec _))

def geometricRank (e : K →+* L) (A : Tensor K) := br (A.over e)

theorem geometric_le_rank (e : K →+* L) (A : Tensor K) : geometricRank e A ≤ rank A :=
  (br_le_rank _).trans (rank_over A e)

theorem mm_over (e : K →+* L) (a b c : ℕ) :
    (mm K a b c).over e = mm L a b c := by
  unfold Tensor.over
  apply congrArg (Tensor.mk (mm K a b c).shape)
  funext i j k
  simp [apply_ite e]

theorem batch_over (e : K →+* L) (r : ℕ) (A : Tensor K) :
    (batch r A).over e = batch r (A.over e) := by
  unfold Tensor.over
  apply congrArg (Tensor.mk (batch r A).shape)
  funext i j k
  simp [unitTensor,apply_ite e]

/-- One exponent and one cutoff for every base field and extension. -/
theorem over_base :
    ∃ c : ℝ, (1:ℝ)/11550 < c ∧ ∃ N : ℕ,
      ∀ {K : Type u} {L : Type v} [Field K] [Field L] [Infinite L],
      Geometry L → ∀ e : K →+* L, ∀ n : ℕ, N ≤ n →
      let t := (n:ℝ)^(9/4:ℝ) * Real.log (n:ℝ)^c
      t ≤ geometricRank e (square K n) ∧ t ≤ rank (square K n) ∧
        ∀ m : ℕ, Circuit.Computes (square K n) m → t ≤ 2*m := by
  obtain ⟨c,hc,N,h⟩ := Geometry.square_lower.{v}
  refine ⟨c,hc,N,?_⟩
  intro K L _ _ _ g e n hn t
  have p : t ≤ geometricRank e (square K n) := by
    rw [geometricRank,mm_over]
    exact (h g n hn).1
  have q := p.trans (Nat.cast_le.mpr (geometric_le_rank _ _))
  refine ⟨p,q,fun m hm => q.trans ?_⟩
  exact_mod_cast hm.rank_bound

end
end BorderRank
