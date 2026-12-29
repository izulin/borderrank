import BorderRank.SteeringShapeSplit

/-! At a variable terminal scale every accepted output supplies a batch.
The available credit pays for enough outputs to restore the reserved wire. -/
set_option autoImplicit false
set_option exponentiation.threshold 3000
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Steering.Frame
open ThinMatmul.Border Real
universe u
variable {F : Type u} [Field F] {G : Goal F} {d k j t : ℕ} {A : Frame d k}
    {T : Tensor F} {J : Job}

def supply (R : ℕ) (T : Tensor F) (t : ℕ) (U : Tensor F) :=
  ∃ m : ℕ, R^1200 ≤ 1000000*m ∧ Deg (copies t U) (copies m T)

def collect (R : ℕ) (T : Tensor F) (t : ℕ) (U : Tensor F) :=
  Deg (copies t U) (copies (R^2200) T)

theorem supply_count {R H m : ℕ} (hh : R^200 ≤ 2*H) (hm : H^6 ≤ 25^3*m) :
    R^1200 ≤ 1000000*m := by
  rw [show 1200 = 200*6 by decide,pow_mul]
  apply (Nat.pow_le_pow_left hh 6).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hm).trans
  exact le_of_eq (by ring)

theorem supply.price (h : A.σ ≤ ceiling) {x : Live}
    (s : supply (Clock.R k) T t (Layer.tensor F (A.layer J) x)) :
    ∃ m : ℕ, (A.layer J).score x * (Clock.R k:ℝ)^2200 ≤ exp ceiling*1000000*m ∧
      Deg (copies t (Layer.tensor F (A.layer J) x)) (copies m T) := by
  obtain ⟨m,hm,dy⟩ := s
  refine ⟨m,?_,dy⟩
  apply (mul_le_mul_of_nonneg_right ((A.layer J).credit x).2 (by positivity)).trans
  change exp A.σ / (Clock.R k:ℝ)^1000 * _ ≤ _
  have hp : 0 < Clock.R k := by unfold Clock.R;positivity
  rw [show 2200 = 1000 + 1200 by decide,pow_add,← mul_assoc,
    div_mul_cancel₀ _ (by positivity),mul_assoc (exp ceiling)]
  exact mul_le_mul (exp_monotone h) (by exact_mod_cast hm) (by positivity) (by positivity)

theorem supply.sum (h : A.σ ≤ ceiling)
    (s : ∀ x, 0 < (A.layer J).chance x →
      supply (Clock.R k) T t (Layer.tensor F (A.layer J) x)) (xs : List Live) :
    ∃ m : ℕ, Stock.credit (A.layer J).score xs * (Clock.R k:ℝ)^2200 ≤ exp ceiling*1000000*m ∧
      Deg (copies t (Stock.stock (Layer.tensor F (A.layer J)) xs)) (copies m T) := by
  induction xs with
  | nil => exact ⟨0,by simp [Stock.credit],no_copies ..⟩
  | cons x xs ih =>
    obtain ⟨n,hn,dn⟩ := ih
    rw [Stock.stock,show Stock.credit (A.layer J).score (x::xs) =
      (A.layer J).score x + Stock.credit (A.layer J).score xs by simp [Stock.credit],add_mul]
    by_cases hx : 0 < (A.layer J).score x
    · obtain ⟨m,hm,dm⟩ := supply.price h (s x (Layer.scored hx))
      refine ⟨m+n,?_,?_⟩
      · rw [Nat.cast_add,mul_add]
        exact add_le_add hm hn
      apply (Deg.swap ..).trans
      apply (Deg.distrib ..).trans
      exact ((((Deg.swap ..).trans dm).sum ((Deg.swap ..).trans dn))).trans (join_copies ..)
    exact ⟨n,add_le_of_nonpos_of_le (mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_gt hx) (by positivity)) hn,(independently _ (Deg.dropL ..)).trans dn⟩

theorem collect_value (h : A.Valid j (Clock.R k)) :
    exp ceiling*1000000 ≤ owes G A := by
  have hlim : A.σ ≤ ceiling-1 := by
    have b : (1:ℝ)/((Clock.R k:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    apply h.charge.trans
    unfold cap ceiling
    linarith [show (0:ℝ) ≤ 1/((d:ℝ)+j) by positivity]
  have u : 1000000 ≤ 9*(2*(G.C:ℝ)+3)^6*2^84*2*2^1000 := by
    have v := one_le_pow₀ (show (1:ℝ) ≤ 2*G.C+3 by linarith [Nat.cast_nonneg (α:=ℝ) G.C]) (n:=6)
    exact le_trans (by norm_num : (1000000:ℝ) ≤ 9*1*2^84*2*2^1000)
      (by gcongr)
  unfold owes Layer.unitCost
  rw [mul_comm (exp ceiling)]
  exact (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans
    (le_mul_of_one_le_left (by positivity) (by linarith))

theorem collect_goal (h : A.Valid j (Clock.R k)) (ok : G.ok = collect (Clock.R k) T t)
    (s : ∀ x, 0 < (A.layer J).chance x →
      supply (Clock.R k) T t (Layer.tensor F (A.layer J) x)) :
    proves G A J := by
  intro xs hx
  have e := (collect_value (G:=G) h).trans hx.le
  obtain ⟨m,hm,dg⟩ := supply.sum (h.charge.trans (cap_max ..)) s xs
  have hsize : Clock.R k^2200 ≤ m := by
    have q := (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (Clock.R k:ℝ)^2200)).trans hm
    exact_mod_cast le_of_mul_le_mul_left q (by positivity : 0 < exp ceiling*1000000)
  rw [ok]
  exact ⟨_,dg.trans (copy_le T hsize),Deg.refl _⟩

end BorderRank.Steering.Frame
