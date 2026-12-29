import BorderRank.TripodPlay
import BorderRank.TripodPhaseStages
import BorderRank.TripodCutExact

/-! Integral assembly with an exactly compensating first halving. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped
open Real Finset Steering GoodPath Targets
open Walk (Leg Size)
set_option maxHeartbeats 1200000
variable {r n p : ℕ} {d z : Triple} {a b : Size}

private theorem cut_first (hr : 672 ≤ r) (hp : 0 < p) (hz : Interior z)
    (hv : Interior (thirds+d)) (hd : ‖z-(thirds+d)‖ ≤ 1/12)
    (hf : Fits p (2^(n+1)*p) (2^(n+2)*(r*p)) (r*p) z a b) :
    ∃ as a' w, Ready a a' as ∧ Block as (w-thirds) (log 2) (1/r) ∧
      (∀ i, (2*(2^(n+1):ℝ)-1)*z i = 2^(n+1)*w i + ((2^(n+1):ℝ)-1)*(thirds+d) i) ∧
      Fits p (2^n*p) (2^(n+1)*(r*p)) (r*p) (thirds+d) a' b := by
  rw [pow_succ' 2 (n+1),mul_assoc] at hf
  have hlen : r*(2^(n+1)*p) = 2^(n+1)*(r*p) := by ring
  have hl : 2*(r*p) ≤ 2^(n+1)*(r*p) :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
  have hdiv : p ∣ 2^(n+1)*p := dvd_mul_left _ _
  have hratio : 2^(n+1)*p ≤ 4*(2^n*p) := by rw [pow_succ',mul_assoc]; omega
  obtain ⟨l,w,a',hl',hdiff,hdisc,hw,_,_,he,hfit⟩ :=
    cut_exact hr (by positivity) hlen hl hdiv hratio hz hv hd hf
  have hh := hfit.left
  rw [← hlen] at hh
  refine ⟨halving l,a',w,ready_halving (by omega) hl' hh hdiff,?_,?_,hfit⟩
  · exact block_one (by omega) hl' (by simpa using hw) (by simpa using hdisc)
  · intro i
    specialize he i
    push_cast at he
    apply mul_right_cancel₀ (show (r:ℝ)*p ≠ 0 by have : 0 < r := (by omega); positivity)
    linarith only [he]

private theorem uniform (hr : 672 ≤ r) (hp : 0 < p) (hv : Interior (thirds+d))
    (hf : Fits p (2^n*p) (2^(n+1)*(r*p)) (r*p) (thirds+d) a b) :
    ∃ as, Ready a b as ∧ Block as d ((n+1:ℝ)*log 2) ((n+1:ℝ)/r) := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hf
    obtain ⟨l,hl,hdiff,hdisc⟩ := last (show 1 ≤ r by omega) hp rfl hf
    refine ⟨halving l,ready_halving (by omega) hl hf.right hdiff,?_⟩
    simpa using block_one (by omega) hl (norm_simplex hv.1 hv.lo) hdisc
  | succ n ih =>
    obtain ⟨as,a',w,h₁,h₂,he,hfit⟩ := cut_first hr hp hv hv (by simp) hf
    obtain ⟨bs,h₃,h₄⟩ := ih hfit
    have hw : w = thirds + d := by
      funext i
      apply mul_left_cancel₀ (show (2:ℝ)^(n+1) ≠ 0 by positivity)
      linarith only [he i]
    rw [hw,add_sub_cancel_left] at h₂
    refine ⟨as++bs,h₁.append h₃,?_⟩
    rw [Nat.cast_succ]
    convert h₂.append h₄ using 1 <;> ring

/-- Time and mesh error are additive. Only the first halving differs
from a constant prescription. Its change is fixed by the time left. -/
structure Schedule {r : ℕ} (a b : Size) (d : Triple) (h ε : ℝ) where
  first : List Move
  rest : List Move
  t : ℝ
  δ : ℝ
  elapsed : h = log 2 + t
  error : ε = 1/r + δ
  ready : Ready a b (first++rest)
  one : Block first ((exp (-t)-1) • d) (log 2) (1/r)
  more : Block rest d t δ

theorem schedule (hn : 2 ≤ n) (hr : 672 ≤ r) (hp : 0 < p)
    (hd : total d = 0) (hsmall : ‖d‖ ≤ 1/12)
    (hf : Fits p (2^(n-1)*p) (2^n*(r*p)) (r*p) thirds a b) :
    Nonempty (Schedule (r := r) a b d (n*log 2) ((n:ℝ)/r)) := by
  have hv : Interior (thirds+d) := by
    constructor
    · rw [Fin.sum_univ_three]
      exact (total_add _ _).trans (by rw [thirds_total,hd,add_zero])
    · intro i
      change 1/4 ≤ 1/3 + d i
      linarith [abs_le.mp ((coord_le _ _).trans hsmall : |d i| ≤ 1/12)]
  have hsub : ‖thirds - (thirds+d)‖ ≤ 1/12 := by simpa using hsmall
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  obtain ⟨as,a',w,h₁,h₂,he,hfit⟩ := cut_first hr hp thirds_interior hv hsub hf
  obtain ⟨bs,h₃,h₄⟩ := uniform hr hp hv hfit
  have hw : w-thirds = (exp (-((k+1:ℝ)*log 2))-1) • d := by
    rw [exp_neg,← Nat.cast_succ,exp_nat_mul,exp_log (by norm_num)]
    funext i
    rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    have hh := he i
    rw [Pi.add_apply] at hh
    unfold thirds at hh
    rw [← Nat.succ_eq_add_one] at hh
    field_simp
    linarith only [hh]
  rw [hw] at h₂
  exact ⟨⟨as,bs,_,_,by push_cast; ring,by push_cast; ring,h₁.append h₃,h₂,h₄⟩⟩

end BorderRank.Tripod.Capped
