import BorderRank.ExceptionalSource

/-! # Integrating the one-phase kernel comparison against future costs -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace BorderRank.Exceptional.Line
open Real Finset Stop Gauss MeasureTheory
variable {k i j : ℕ} {s t a : ℝ}

theorem interchange {α : Type*} (μ : Steering.Law α) (f : α → Pt → ℝ)
    (h : ∀ y, Integrable (f y)) :
    Integrable (fun z => μ.expect (fun y => f y z)) ∧
    μ.expect (fun y => ∫ z, f y z) = ∫ z, μ.expect (fun y => f y z) := by
  induction μ with
  | pure x => exact ⟨h x,rfl⟩
  | split p lo hi l r hl hr =>
    simp only [Steering.Law.expect]
    have a := hl.1.const_mul (1-p)
    have b := hr.1.const_mul p
    exact ⟨a.add b, by rw [integral_add a b, integral_const_mul,integral_const_mul,hl.2,hr.2]⟩

theorem integrated {α : Type*} (μ : Steering.Law α) (x : Pt) (y : α → Pt) (D : α → ℝ)
    (A B : ℝ) (ht : 0 < t) (hs : 0 < s)
    (e : ∀ z, μ.expect (fun i => G t (y i) z * D i) ≤ G s x z*A + B*G (2*s) x z)
    {F : Fn} (hf : Nice F) (hp : ∀ z, 0 ≤ F z) :
    μ.expect (fun i => H t (y i) F * D i) ≤ H s x F * A + B*H (2*s) x F := by
  have int := interchange μ (fun i z => G t (y i) z * F z * D i)
    (fun i => (hf.int ht (y i)).mul_const (D i))
  have ha := (hf.int hs x).mul_const A
  have hb := (hf.int (show 0 < 2*s by positivity) x).const_mul B
  have res : ∀ z, μ.expect (fun i => G t (y i) z * F z * D i) ≤
      (G s x z * F z) * A + B*(G (2*s) x z * F z) := by
    intro z
    simp_rw [show ∀ i, G t (y i) z*F z*D i = F z*(G t (y i) z*D i) by intro i;ring]
    rw [μ.expect_mul]
    exact (mul_le_mul_of_nonneg_left (e z) (hp z)).trans_eq (by ring)
  have w := integral_mono int.1 (ha.add hb) res
  simp only [integral_mul_const] at int
  simp only [Pi.add_apply] at w
  rw [← int.2, integral_add ha hb, integral_mul_const, integral_const_mul] at w
  exact w

namespace Roster
open Steering Tripod
variable (r : Roster k) {x : Position} {μ : Steering.Law Position} {γ : ℝ} {H₀ : Arms}

def transport (i : ℕ) (x y : Pt) :=
  r.total i x/(r.board i).raw (smooth k-span k) y

theorem convolve (d : Drift)
    (est : Estimates k H₀ γ (r.grad i (atPoint H₀ x)) x μ)
    (hs : smooth k ≤ s) (hs' : s ≤ M k) {F : Fn} (hf : Nice F) (hp : ∀ z, 0 ≤ F z) :
    μ.expect (fun y => Gauss.H (s-span k) (atPoint H₀ y) F *
      r.transport i (atPoint H₀ x) (atPoint H₀ y)) ≤
      Gauss.H s (atPoint H₀ x) F *
        (1+span k/poly k^6*(ratio (r.board i) k (atPoint H₀ x)+1/s)) +
        dust k*Gauss.H (2*s) (atPoint H₀ x) F :=
  integrated μ _ _ _ _ _ ((smudge r.toLarge).trans_le (sub_le_sub_right hs _))
    ((smooth_pos k).trans_le hs) (d r.toLarge (r.active i) hs hs'
      (fun _ hl => r.time_hi hl) est) hf hp

theorem source_top (h : Weight a) (i : ℕ) (x : Pt) :
    source k a (r.board i) x ≤ M k^12 := by
  have b := (r.active i).rate_bound le_rfl x
  have c := (le_mul_of_one_le_right ((r.board i).rate_nonneg le_rfl x)
    (smooth_one k)).trans (b.trans (r.bound i x))
  have f : dust k ≤ 1 := exp_le_one_iff.mpr (by linarith only [poly_pos k])
  apply (source_high h r.toLarge (r.active i) x).trans
  apply le_trans _ (pow_le_pow_left₀ (poly_pos k).le r.toLarge.p_le 12)
  linarith only [f,mul_le_mul_of_nonneg_left c (poly_pos k).le,one_le_pow₀ (poly_ge k) (n:=11),
    pmul r.big (by norm_num : (1001:ℝ) ≤ 10^40) (by decide : 11 < 12)]

theorem advance_one (d : Drift) (h : Weight a)
    (est : Estimates k H₀ γ (r.grad i (atPoint H₀ x)) x μ)
    (hij : i+1 ≤ j) (hj : j < rounds k) :
    μ.expect (fun y => r.running a (i+1) j (atPoint H₀ y) *
      r.transport i (atPoint H₀ x) (atPoint H₀ y)) ≤
      r.running a i j (atPoint H₀ x) +
      span k/poly k^6*(ratio (r.board i) k (atPoint H₀ x)*r.running a i j (atPoint H₀ x) +
        r.running a i j (atPoint H₀ x)/delay k i j) +
      span k*dust k * M k^12 := by
  have hi : i ≤ j := by omega
  have e := r.convolve d est (delay_le hi _) (delay_upper r.toLarge hj.le i)
    (source_nice k a (r.board j)) (source_nonneg h _ _)
  have t : 0 < 2*delay k i j := by have := delay_pos hi k; positivity
  have b := H_mono t (atPoint H₀ x) (source_nice k a (r.board j)) (Nice.const _)
    (r.source_top h j)
  rw [H_const t] at b
  unfold running
  simp_rw [delay_sub,mul_assoc (span k) _ (r.transport i _ _)]
  rw [μ.expect_mul]
  apply (mul_le_mul_of_nonneg_left e (span_pos _).le).trans
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg (span_pos k).le (dust_pos k).le)]

theorem advance_cash (d : Drift)
    (est : Estimates k H₀ γ (r.grad i (atPoint H₀ x)) x μ) :
    μ.expect (fun y => poly k^2*floor k*r.transport i (atPoint H₀ x) (atPoint H₀ y)) ≤
      poly k^2*floor k +
      span k/poly k^6*(ratio (r.board i) k (atPoint H₀ x)*(poly k^2*floor k) +
        poly k^2*floor k/M k) + poly k^2*floor k*dust k := by
  have h : smooth k ≤ M k := (delay_le (Nat.zero_le 0) k).trans
    (delay_upper r.toLarge (Nat.zero_le _) 0)
  have e := r.convolve d est h le_rfl (Nice.const 1) (fun _ => zero_le_one)
  simp only [H_const ((smudge r.toLarge).trans_le (sub_le_sub_right h _)),H_const (M_pos k),
    H_const (mul_pos (by norm_num : (0:ℝ) < 2) (M_pos k)), one_mul,mul_one] at e
  rw [μ.expect_mul]
  apply (mul_le_mul_of_nonneg_left e (mul_nonneg (sq_nonneg _) (floor_pos _).le)).trans
  exact le_of_eq (by ring)

end Roster
end BorderRank.Exceptional.Line
