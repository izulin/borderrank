import BorderRank.TripodWalk

/-! # Appendix B. Selecting a fixed, nonadaptive list of targets -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace BorderRank.Tripod.Walk
open Real

/-- The comparison between actual and proxy log dimensions holds on
every path, including paths with many resets. -/
structure Valid (s : State) : Prop where
  nonneg : 0 ≤ s.resets
  low : ∀ i, s.proxy i - s.resets ≤ s.d i
  high : ∀ i, s.d i ≤ s.proxy i + 4*s.energy

theorem valid_start : Valid start := by
  constructor <;> simp [start]

theorem valid_step {s : State} (v : Valid s) (n : ℕ) (c : Choice) :
    Valid (step n s c) := by
  have ht := theta_pos n
  have lo := theta_tau n
  have hi := tau_le n
  constructor
  · dsimp only [step]
    unfold bit
    split <;> nlinarith [v.nonneg]
  · intro i
    dsimp only [step]
    unfold hit bit
    split_ifs <;> linarith only [lo,ht,v.low i]
  · intro i
    dsimp only [step]
    unfold hit bit
    split_ifs <;> nlinarith only [hi,ht,v.high i,sq_nonneg (theta n)]

variable (h : Arms)

theorem process_bound (n : ℕ) (s : State) (v : Valid s) (f g : State → ℝ)
    (ok : ∀ t, Valid t → t.time = s.time + time n → t.energy = s.energy + energy n →
       f t ≤ g t) : (process h n s).avg f ≤ (process h n s).avg g := by
  induction n generalizing s with
  | zero =>
    simp only [process,Law.single]
    exact ok s v (by simp [time]) (by simp [energy])
  | succ n ih =>
    rw [process_avg,process_avg]
    refine (lottery h n).mono (fun c => ih _ (valid_step v n c) ?_)
    intro t val et eq
    exact ok t val (by simpa [time,step,add_assoc] using et)
      (by simpa [energy,step,add_assoc] using eq)

def allowance (L : ℝ) (i : Leg) := 1 + rho h i ^ 2 * L

def cap (L : ℝ) (i : Leg) :=
  (1 - rho h i ^ 2)*L + 30*(1+rho h i * √L)

def loss (L : ℝ) (s : State) :=
  P h s ^ 2 / 400 + s.resets/10 +
    M h 0 s ^ 2 / (400*allowance h L 0) +
    M h 1 s ^ 2 / (400*allowance h L 1) +
    M h 2 s ^ 2 / (400*allowance h L 2)

theorem allowance_pos {L : ℝ} (hl : 0 ≤ L) (i : Leg) : 0 < allowance h L i := by
  unfold allowance
  positivity

theorem cap_nonneg {L : ℝ} (hl : 0 ≤ L) (i : Leg) : 0 ≤ cap h L i := by
  have h1 := rho_pos h i
  have h2 : 0 ≤ 1-rho h i ^ 2 := by nlinarith [rho_lt h i]
  unfold cap
  positivity

theorem cap_price (L : ℝ) : price h (cap h L) ≤ L + 34 + 90*h.A*√L := by
  have c := h.center
  unfold score at c
  norm_num [price,cap,rho]
  linarith only [congrArg (fun z => z*L) c,h.length_le,
    congrArg (fun z => z*√L) h.tX,congrArg (fun z => z*√L) h.uY,
    congrArg (fun z => z*√L) h.vZ]

theorem loss_estimate (n : ℕ) :
    (process h n start).avg (loss h (log ((n:ℝ)+2))) ≤ 1/2 := by
  let L := log ((n:ℝ)+2)
  have hl : 0 ≤ L := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have p := P_estimate h n start
  have q := resets_estimate h n start
  have en := energy_le n
  have p' : P h start = 0 := by simp [P,start,price]
  rw [p'] at p
  have q' : start.resets = 0 := rfl
  rw [q'] at q
  have est (i : Leg) :
      (process h n start).avg (fun s => M h i s ^ 2) / (400 * allowance h L i) ≤ 1/50 := by
    have mi := M_estimate h n start i
    rw [show M h i start = 0 by simp [M,start]] at mi
    have a := allowance_pos h hl i
    apply (div_le_iff₀ (by positivity)).mpr
    unfold allowance L
    linarith only [mi,en,mul_le_mul_of_nonneg_left (time_le n) (sq_nonneg (rho h i))]
  unfold loss
  simp only [Law.add,Law.div]
  unfold L at est
  linarith only [est 0,est 1,est 2,p,q,en]

theorem loss_nonneg {L : ℝ} (hl : 0 ≤ L) {s : State} (v : Valid s) : 0 ≤ loss h L s := by
  have a := v.nonneg
  have b := allowance_pos h hl 0
  have c := allowance_pos h hl 1
  have d := allowance_pos h hl 2
  unfold loss
  positivity

theorem success {L : ℝ} (hl : 0 ≤ L) {s : State} (v : Valid s)
    (ht : s.time ≤ L) (ht' : L ≤ s.time + 3) (he : s.energy ≤ 1)
    (good : loss h L s < 1) :
    L-50 ≤ price h s.d ∧ ∀ i, s.d i ≤ cap h L i := by
  let r (i : Leg) := M h i s ^ 2 / (400*allowance h L i)
  have e (i : Leg) : 0 ≤ r i := by
    have a := allowance_pos h hl i
    unfold r
    positivity
  change P h s ^ 2 / 400 + s.resets/10 + r 0 + r 1 + r 2 < 1 at good
  have p : -20 ≤ P h s := by
    nlinarith only [good,e 0,e 1,e 2,v.nonneg,sq_nonneg (P h s+20)]
  have q : s.resets ≤ 10 := by
    linarith only [good,e 0,e 1,e 2,sq_nonneg (P h s)]
  constructor
  · have d : price h s.proxy - (h.X+h.Y+h.Z)*s.resets ≤ price h s.d := by
      unfold price
      linarith only [mul_le_mul_of_nonneg_left (v.low 0) h.Xpos.le,
        mul_le_mul_of_nonneg_left (v.low 1) h.Ypos.le,
        mul_le_mul_of_nonneg_left (v.low 2) h.Zpos.le]
    unfold P at p
    linarith only [ht',p,d,mul_le_mul h.length_le q v.nonneg (by norm_num : (0:ℝ) ≤ 9/8)]
  · intro i
    have hr : r i ≤ 1 := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl <;>
        linarith only [good,e 0,e 1,e 2,sq_nonneg (P h s),v.nonneg]
    have a := allowance_pos h hl i
    have b := rho_pos h i
    have c := rho_lt h i
    have m : M h i s ≤ 20*(1+rho h i * √L) := by
      have m2 := (div_le_iff₀ (show 0 < 400*allowance h L i by positivity)).mp hr
      have hi : M h i s ^ 2 ≤ (20*(1+rho h i * √L))^2 := by
        unfold allowance at m2
        linarith only [m2,congrArg (fun z => rho h i ^ 2 * z) (Real.sq_sqrt hl),
          mul_nonneg b.le (Real.sqrt_nonneg L)]
      rw [sq_le_sq,abs_of_pos (show 0 < 20*(1+rho h i * √L) by positivity)] at hi
      exact le_trans (le_abs_self _) hi
    have corr : -2 ≤ 2 * rho h i * (indicator s.o i - indicator 0 i) := by
      unfold indicator
      split_ifs <;> linarith
    have nn : 0 ≤ 1-rho h i ^ 2 := by nlinarith
    unfold cap
    unfold M at m
    linarith only [m,corr,mul_le_mul_of_nonneg_left ht nn,he,v.high i,
      mul_nonneg b.le (Real.sqrt_nonneg L)]

open Classical in
def payoff (b : Leg → ℝ) (s : State) :=
  if ∀ i, s.d i ≤ b i then exp (price h s.d) else 0

theorem payoff_estimate (n : ℕ) :
    ((n:ℝ)+2)/(2*exp 50) ≤
      (process h n start).avg (payoff h (cap h (log ((n:ℝ)+2)))) := by
  let L := log ((n:ℝ)+2)
  have hl : 0 ≤ L := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have a := loss_estimate h n
  have lo : ((n:ℝ)+2)/(2*exp 50) ≤
      (process h n start).avg (fun t => exp (L-50) * (1 + (-1)*loss h L t)) := by
    rw [Law.scale,Law.add,Law.const,Law.scale]
    have b : ((n:ℝ)+2)/(2*exp 50) = exp (L-50)*(1/2) := by
      rw [exp_sub,exp_log (show 0 < (n:ℝ)+2 by positivity)]
      ring
    rw [b]
    exact mul_le_mul_of_nonneg_left (by unfold L; linarith only [a]) (exp_pos _).le
  apply lo.trans
  apply process_bound _ _ _ valid_start
  intro t v et eq
  simp only [start,zero_add] at et eq
  unfold payoff
  by_cases good : loss h L t < 1
  · obtain ⟨p,c⟩ := success h hl v (by rw [et]; exact time_le n)
      (by rw [et]; unfold L; linarith [log_le n,energy_le n]) (by rw [eq]; exact energy_le n) good
    rw [ite_eq_left c]
    exact le_trans (mul_le_of_le_one_right (exp_pos _).le
      (by linarith only [loss_nonneg h hl v])) (exp_le_exp.mpr p)
  · apply le_trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith))
    split <;> positivity

def fixed (b : Leg → ℝ) : List Leg → State → ℝ
  | [],s => payoff h b s
  | j :: l,s => (1-theta l.length) * fixed b l (step l.length s (j,false)) +
                     theta l.length * fixed b l (step l.length s (j,true))

def tapes : ℕ → Law (List Leg)
  | 0 => Law.single []
  | n+1 => (targets h).bind fun j => (tapes n).map fun l => j::l

theorem tapes_max (n : ℕ) (f : List Leg → ℝ) :
    ∃ l : List Leg, l.length = n ∧ (tapes h n).avg f ≤ f l := by
  induction n generalizing f with
  | zero => exact ⟨[],rfl,le_rfl⟩
  | succ n ih =>
    let v (j : Leg) := (tapes h n).avg (fun l => f (j::l))
    have ex : ∃ j, (targets h).avg v ≤ v j := by
      by_contra! ha
      have low : (targets h).avg v * (z h 0 + z h 1 + z h 2) > (targets h).avg v := by
        have h0 := mul_lt_mul_of_pos_left (ha 0) (z_pos h 0)
        have h1 := mul_lt_mul_of_pos_left (ha 1) (z_pos h 1)
        have h2 := mul_lt_mul_of_pos_left (ha 2) (z_pos h 2)
        dsimp only [targets] at *
        linarith only [h0,h1,h2]
      rw [z_sum,mul_one] at low
      exact (lt_irrefl _ low)
    obtain ⟨j,hj⟩ := ex
    obtain ⟨l,hl,vv⟩ := ih (fun l => f (j::l))
    exact ⟨j::l,by simp [hl],by rw [tapes]; exact hj.trans vv⟩

theorem tapes_avg (b : Leg → ℝ) (n : ℕ) (s : State) :
    (tapes h n).avg (fun l => fixed h b l s) = (process h n s).avg (payoff h b) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tapes,process_avg,lottery_avg]
    change (targets h).avg (fun j => (tapes h n).avg (fun l => fixed h b (j::l) s)) = _
    congr 1
    funext j
    have eq : (tapes h n).avg (fun l => fixed h b (j::l) s) =
       (tapes h n).avg (fun l =>
         (1-theta n)*fixed h b l (step n s (j,false)) +
         theta n *fixed h b l (step n s (j,true))) := by
      clear ih
      generalize n = m
      suffices ∀ f g : List Leg → ℝ, (∀ l, l.length = m → f l = g l) →
          (tapes h m).avg f = (tapes h m).avg g by
        apply this
        intro l hl
        rw [fixed,hl]
      induction m with
      | zero => exact fun f g hh => hh [] rfl
      | succ m im =>
        intro f g he
        rw [tapes]
        change (targets h).avg (fun j => (tapes h m).avg (fun l => f (j::l))) =
          (targets h).avg (fun j => (tapes h m).avg (fun l => g (j::l)))
        congr 1
        funext j
        exact im _ _ (fun l hl => he _ (by simp [hl]))
    rw [eq,Law.add,Law.scale,Law.scale,ih,ih]

theorem select (n : ℕ) :
    ∃ l : List Leg, l.length = n ∧
      ((n:ℝ)+2)/(2*exp 50) ≤ fixed h (cap h (log ((n:ℝ)+2))) l start := by
  obtain ⟨l,hl,le⟩ := tapes_max h n (fun l => fixed h (cap h (log ((n:ℝ)+2))) l start)
  rw [tapes_avg] at le
  exact ⟨l,hl,(payoff_estimate h n).trans le⟩

end BorderRank.Tripod.Walk
