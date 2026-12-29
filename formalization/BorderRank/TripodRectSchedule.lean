import BorderRank.TripodRectCut
import BorderRank.TripodPhaseStages


/-! Integral assembly with an exactly compensating first halving. -/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Tripod.Capped.Rect
open Real Finset Steering GoodPath Targets
open Walk (Leg Size)
open Shape (Direction)
set_option maxHeartbeats 1200000
variable {g : Direction} {r n p : ℕ} {d z : Triple} {a b : Size}

structure Batch (g : Direction) (as : List Move) (d : Triple) (h ε : ℝ) : Prop where
  base : Block as (g.z+d-thirds) h ε

theorem block_one {l : Plan} (hr : 1 ≤ r) (hl : l.length = r)
    (hv : ‖g.z+d‖ ≤ 1) (hd : Discrepancy l (g.z+d) 14) :
    Batch g (halving l) d (log 2) (1/r) :=
  ⟨Capped.block_one hr hl (by simpa using hv) (by simpa using hd)⟩

theorem Batch.append {as bs : List Move} {h t ε δ : ℝ}
    (ha : Batch g as d h ε) (hb : Batch g bs d t δ) : Batch g (as++bs) d (h+t) (ε+δ) :=
  ⟨ha.base.append hb.base⟩

private theorem cut_first (hr : 112 ≤ (r:ℝ)*g.c) (hp : 0 < p) (hz : Shape.Interior g z)
    (hv : Shape.Interior g (g.z+d)) (hd : ‖z-(g.z+d)‖ ≤ g.c)
    (hf : Fits p (2^(n+1)*p) (2^(n+2)*(r*p)) (r*p) z a b) :
    ∃ as a' w, Ready a a' as ∧ Batch g as (w-g.z) (log 2) (1/r) ∧
      (∀ i, (2*(2^(n+1):ℝ)-1)*z i = 2^(n+1)*w i + ((2^(n+1):ℝ)-1)*(g.z+d) i) ∧
      Fits p (2^n*p) (2^(n+1)*(r*p)) (r*p) (g.z+d) a' b := by
  have hr₀ : 1 ≤ r := Nat.pos_of_ne_zero (by intro he;rw [he] at hr;norm_num at hr)
  rw [pow_succ' 2 (n+1),mul_assoc] at hf
  have hlen : r*(2^(n+1)*p) = 2^(n+1)*(r*p) := by ring
  have hl : 2*(r*p) ≤ 2^(n+1)*(r*p) :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
  have hdiv : p ∣ 2^(n+1)*p := dvd_mul_left _ _
  have hratio : 2^(n+1)*p ≤ 4*(2^n*p) := by rw [pow_succ',mul_assoc]; omega
  obtain ⟨l,w,a',hl',hdiff,hdisc,hw,_,_,he,hfit⟩ :=
    Shape.cut_exact hr (by positivity) hlen hl hdiv hratio hz hv hd hf
  have hh := hfit.left
  rw [← hlen] at hh
  refine ⟨halving l,a',w,ready_halving (by omega) hl' hh hdiff,?_,?_,hfit⟩
  · exact block_one (by omega) hl' (by simpa using hw) (by simpa using hdisc)
  · intro i
    specialize he i
    push_cast at he
    apply mul_right_cancel₀ (show (r:ℝ)*p ≠ 0 by positivity)
    linarith only [he]

private theorem uniform (hr : 112 ≤ (r:ℝ)*g.c) (hp : 0 < p) (hv : Shape.Interior g (g.z+d))
    (hf : Fits p (2^n*p) (2^(n+1)*(r*p)) (r*p) (g.z+d) a b) :
    ∃ as, Ready a b as ∧ Batch g as d ((n+1:ℝ)*log 2) ((n+1:ℝ)/r) := by
  have hr₀ : 1 ≤ r := Nat.pos_of_ne_zero (by intro he;rw [he] at hr;norm_num at hr)
  induction n generalizing a with
  | zero =>
    simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hf
    obtain ⟨l,hl,hdiff,hdisc⟩ := last (show 1 ≤ r by omega) hp rfl hf
    refine ⟨halving l,ready_halving (by omega) hl hf.right hdiff,?_⟩
    simpa using block_one (by omega) hl (Shape.norm_simplex hv.1 hv.lo) hdisc
  | succ n ih =>
    obtain ⟨as,a',w,h₁,h₂,he,hfit⟩ := cut_first hr hp hv hv (by simpa using g.pos.le) hf
    obtain ⟨bs,h₃,h₄⟩ := ih hfit
    have hw : w = g.z + d := by
      funext i
      apply mul_left_cancel₀ (show (2:ℝ)^(n+1) ≠ 0 by positivity)
      linarith only [he i]
    rw [hw,add_sub_cancel_left] at h₂
    refine ⟨as++bs,h₁.append h₃,?_⟩
    rw [Nat.cast_succ]
    convert h₂.append h₄ using 1 <;> ring

/-- Time and mesh error are additive. Only the first halving differs
from a constant prescription. Its change is fixed by the time left. -/
structure Schedule (g : Direction) {r : ℕ} (a b : Size) (d : Triple) (h ε : ℝ) where
  first : List Move
  rest : List Move
  t : ℝ
  δ : ℝ
  elapsed : h = log 2 + t
  error : ε = 1/r + δ
  ready : Ready a b (first++rest)
  one : Batch g first ((exp (-t)-1) • d) (log 2) (1/r)
  more : Batch g rest d t δ

theorem schedule (hn : 2 ≤ n) (hr : 112 ≤ (r:ℝ)*g.c) (hp : 0 < p)
    (hd : total d = 0) (hsmall : ‖d‖ ≤ g.c)
    (hf : Fits p (2^(n-1)*p) (2^n*(r*p)) (r*p) g.z a b) :
    Nonempty (Schedule g (r := r) a b d (n*log 2) ((n:ℝ)/r)) := by
  have hv : Shape.Interior g (g.z+d) := by
    constructor
    · rw [Fin.sum_univ_three]
      exact (total_add _ _).trans (by rw [g.normalized,hd,add_zero])
    · intro i
      change 2*g.c ≤ g.z i + d i
      linarith [g.lower i,abs_le.mp ((coord_le _ _).trans hsmall : |d i| ≤ g.c)]
  have hsub : ‖g.z - (g.z+d)‖ ≤ g.c := by simpa using hsmall
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  obtain ⟨as,a',w,h₁,h₂,he,hfit⟩ := cut_first hr hp (Shape.base_interior g) hv hsub hf
  obtain ⟨bs,h₃,h₄⟩ := uniform hr hp hv hfit
  have hw : w-g.z = (exp (-((k+1:ℝ)*log 2))-1) • d := by
    rw [exp_neg,← Nat.cast_succ,exp_nat_mul,exp_log (by norm_num)]
    funext i
    rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    have hh := he i
    rw [Pi.add_apply] at hh
    rw [← Nat.succ_eq_add_one] at hh
    field_simp
    linarith only [hh]
  rw [hw] at h₂
  exact ⟨⟨as,bs,_,_,by push_cast; ring,by push_cast; ring,h₁.append h₃,h₂,h₄⟩⟩

end BorderRank.Tripod.Capped.Rect
