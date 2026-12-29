import BorderRank.SteeringPhaseRun

/-! The constructive square station bound. The number of initial copies
and the wire padding factor are independent of the desired matrix size. -/
set_option autoImplicit false
set_option exponentiation.threshold 500
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Steering.Frame
open ThinMatmul.Border Real GoodPath
universe u
variable {F : Type u} [Field F] {G : Goal F} {k d j C : ℕ} {A : Frame d k}
    {κ : ℝ} {a : Sizes} {f : Payoff} {O : Origin k C}

def margin (k₀ d : ℕ) (B : ℝ) :=
  (radius B:ℝ)*Clock.R k₀ + ceiling + log 4 + 30*log (Clock.R k₀) - d

def stock (C : ℕ) := ⌈4*ceiling*Layer.unitCost C ceiling⌉₊ + 1
def budget (B : ℝ) (d : ℕ) := stock (radius B+8)*(⌊exp d⌋₊*(2*(1+2)))^3

theorem useful (h : A.Valid j (Clock.R k)) (hr : 32 ≤ Clock.R k) :
    4 ≤ A.H ∧ A.H ≤ A.K := by
  have e := (h.sizes.exit hr (by have := h.moves;omega)).1
  have t := (Resize.basics hr (by positivity) e).1
  have p : (8:ℝ) ≤ (Clock.R k:ℝ)^200 := by
    exact (show (8:ℝ) ≤ Clock.R k by exact_mod_cast (show 8 ≤ Clock.R k by omega)).trans
      (le_self_pow₀ (by exact_mod_cast (show 1 ≤ Clock.R k by omega)) (by decide))
  exact ⟨by exact_mod_cast (show (4:ℝ) ≤ A.H by linarith),
    h.sizes.high.trans ((Nat.le_mul_of_pos_left _ h.lo).trans h.sizes.main)⟩

def meets (F : Type u) [Field F] (t : Triple) (X : Tensor F) :=
  ∃ a w o H K, 4 ≤ H ∧ H ≤ K ∧ (∀ i, H^2 ≤ w i) ∧ (∀ i, 1 ≤ a i) ∧
    (∀ i, ∃ x : ℝ, t i ≤ x ∧ ⌊exp x⌋₊ ≤ w i) ∧ station F a w o H K = X

theorem terminal (test : Test κ d) (hr : 32 ≤ Clock.R k) (hj : Clock.R k ≤ d+j)
    (h : A.Valid j (Clock.R k)) (ha : ∀ i, 1 ≤ a i)
    {t : Triple} (ht : G.ok = meets F t)
    (hg : ∀ x, 0 < f.f x → wireTest κ d j x ∧ ∀ i,
      t i ≤ x.gain i + (d:ℝ) - (ceiling+log 4) - 30*log (Clock.R k)) :
    proves G A (beginJob O a f) := by
  have hlimit := h.charge.trans (cap_max ..)
  have hi := h.hi
  rw [D,min_eq_right hj] at hi
  have lo := wire_lower hlimit hi h.lo (by omega)
  have hpay : 0 ≤ owes G A :=
    mul_nonneg (sub_nonneg.mpr hlimit) (by unfold Layer.unitCost; positivity)
  suffices Stock.pays (Layer.tensor F (A.layer (beginJob O a f)))
      (A.layer (beginJob O a f)).score 0 G.ok from
    fun xs hx => this xs (hpay.trans_lt hx)
  apply Stock.terminal
  intro x hx
  obtain ⟨hl,hp⟩ := has (Layer.scored hx)
  obtain ⟨h₁,h₂⟩ := useful h hr
  obtain ⟨w,g⟩ := hg x.2 hp
  rw [ht]
  refine ⟨a,actual A.width x.2,x.2.out,A.H,A.K,h₁,h₂,?_,ha,?_,rfl⟩
  · intro i
    apply (Nat.pow_le_pow_left h.sizes.high 2).trans
    rw [← pow_mul]
    exact wide_wire test hr hj h w hl.2.2.2 i
  intro i
  refine ⟨A.width+x.2.gain i,?_,le_rfl⟩
  linarith [g i]

theorem stock_enough {J : Job} {x : Live}
    (hl : J.live x) (hp : 1/4 ≤ J.chance x) :
    owes G (enter d k) < ((stock G.C*Clock.R k^1000:ℕ):ℝ)*((enter d k).layer J).score x := by
  have hr : 0 < Clock.R k := by unfold Clock.R;positivity
  have e : 4*ceiling*Layer.unitCost G.C ceiling < stock G.C := by
    unfold stock
    rw [Nat.cast_succ]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  rw [Layer.score,live hl]
  simp only [owes,Layer.price,layer,enter,sub_zero,exp_zero,Nat.cast_mul,Nat.cast_pow]
  rw [show (stock G.C:ℝ)*(Clock.R k:ℝ)^1000*(1/(Clock.R k:ℝ)^1000*J.chance x) =
    (stock G.C:ℝ)*J.chance x by field_simp]
  linarith only [e,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) (stock G.C))]

theorem launch (hk : 200 ≤ k) {n : ℕ} (hn : Clock.R k ≤ n)
    (ha : size a ≤ Clock.M k n)
    (x : Position) (hx : ∀ i, x.gain i = 0)
    (ho : O.accept x) (hp : 1/4 ≤ f.f x)
    (pay : proves G (enter d k) (beginJob O a f)) :
    ∃ T, G.ok T ∧ Ranked ((stock G.C*(⌊exp d⌋₊*(2*(1+2)))^3)*2^n) T := by
  have live : (beginJob O a f).live (x,x) := by
    refine ⟨rfl,ho,?_,?_⟩
    · exact fun i => ⟨0,by simp [hx]⟩
    exact fun i => (hx i).ge
  obtain ⟨T,ok,dg⟩ := Stock.start pay _ _ (stock_enough live hp)
  have h := seed F x.out ⌊exp d⌋₊ (stock G.C) 1 hk hn ha
  have eq : actual (enter d k).width x = fun _ => ⌊exp d⌋₊ := by
    funext i; simp [actual,enter,width,hx]
  change Deg (copies _ (station F a (actual (enter d k).width x) x.out
    (Clock.R k^200) (Clock.R k^200))) _ at dg
  rw [eq] at dg
  rw [one_mul (Clock.R k^200)] at h
  exact ⟨T,ok,h.transfer dg⟩

/-- Convert a successful adaptive itinerary into a low-rank output.
The continuation chooses which products to extract from the final stocks. -/
theorem ship [Infinite F] {n k₀ : ℕ} {p : Clock.Route n k₀} {S : Schedule}
    (b : Blueprint p S d C)
    (hk : 200 ≤ k₀) (t : Test S.κ d) (hc : G.C=C+8)
    (first : 2*Clock.R (p.k 0) ≤ n) (more : 0 < p.N)
    (size₀ : size (b.start 0) = Clock.M (p.k 0) (p.u 0))
    (success : ∀ x : Position, (∀ i, x.gain i = 0) → 1/4 ≤ value S p.N 0 x)
    (endgame : ∀ A : Frame d (p.k p.N), A.Valid (p.first p.N) (Clock.R (p.k p.N)) →
      proves G A (beginJob (b.origin p.N le_rfl) (b.start p.N) (survival S 0 p.N))) :
    ∃ T, G.ok T ∧ Ranked ((stock (C+8)*(⌊exp d⌋₊*(2*(1+2)))^3)*2^n) T := by
  have h₀ := hk.trans (p.low 0 (Nat.zero_le _))
  have hr := Clock.large h₀
  have init : (enter d (p.k 0)).Valid (p.first 0) (p.u 0) := by
    rw [Clock.Route.first,p.start,Nat.sub_self]
    exact enter_valid t.large (by omega) (by simpa only [p.start] using p.top _ more)
  have credit : proves G (enter d (p.k 0))
      (beginJob (b.origin 0 (Nat.zero_le _)) (b.start 0) (survival S p.N 0)) := by
    apply travel b hk t hc first (Nat.zero_add p.N) init
    intro A h
    rw [show p.u p.N = Clock.R (p.k p.N) by rw [p.stop,p.endStage]] at h
    exact endgame A h
  let x : Position := ⟨0,fun _ => 0⟩
  have s := success x (fun _ => rfl)
  have acc := (required_in b (Nat.zero_add p.N) x ((by norm_num : (0:ℝ) < 1/4).trans_le s)).1
  rw [p.start] at size₀
  have z := launch h₀ (by omega : Clock.R (p.k 0) ≤ n) size₀.le x (fun _ => rfl) acc s credit
  rwa [hc] at z

theorem deliver (F : Type u) [Field F] [Infinite F] (n k₀ d : ℕ) (B : ℝ)
    (hn : 2*Clock.R k₀ ≤ n) (hk : 200 ≤ k₀) (hd : 1000000 ≤ d)
    (hd' : Frame.cost (Move.rate (1/6/8)/2) ≤ d) (hB : 11000000 ≤ B)
    (hR : minimumScale ≤ (Clock.R k₀:ℝ)) :
    ∃ a w o H K, 4 ≤ H ∧ H ≤ K ∧ (∀ i, H^2 ≤ w i) ∧ (∀ i, 1 ≤ a i) ∧
      (∀ i, ∃ x : ℝ, 4/9*Phase.paid (n*log 2) (Clock.R k₀*log 2) - margin k₀ d B ≤ x ∧
        ⌊exp x⌋₊ ≤ w i) ∧ Ranked (budget B d*2^n) (station F a w o H K) := by
  obtain ⟨p,first,more⟩ := Clock.route hn
  obtain ⟨S,⟨b⟩,success⟩ := success_exists p hk hd hB hR
  let G : Goal F := ⟨radius B+8,meets F
    (fun _ => 4/9*Phase.paid (n*log 2) (Clock.R k₀*log 2)-margin k₀ d B)⟩
  have t : Test S.κ d := by
    rw [b.rate]; exact ⟨div_pos (Move.rate_pos (by norm_num)) (by norm_num),by omega,hd'⟩
  suffices ∃ T, G.ok T ∧ Ranked (budget B d*2^n) T by
    obtain ⟨T,⟨a,w,o,H,K,h₁,h₂,h₃,h₄,h₅,rfl⟩,rank⟩ := this
    exact ⟨a,w,o,H,K,h₁,h₂,h₃,h₄,h₅,rank⟩
  apply ship (G:=G) (square_plan b hk) hk t rfl first more
    (b.narrow _ (Nat.zero_le _)).1.size_eq success
  intro A h
  have r : 32 ≤ Clock.R (p.k p.N) := by rw [p.endStage];have := Clock.large hk;omega
  have j : Clock.R (p.k p.N) ≤ d+p.first p.N := by
    rw [p.endStage,Clock.Route.first,p.stop];omega
  apply terminal t r j h (b.narrow _ le_rfl).1.1 rfl
  intro x hx
  obtain ⟨acc,wire⟩ := required_in (square_plan b hk) (Nat.add_zero p.N) x hx
  refine ⟨wire,?_⟩
  intro i
  rw [b.accept] at acc
  have z := last_window p hk le_rfl le_rfl acc i
  rw [p.endStage]
  unfold margin
  linarith

end BorderRank.Steering.Frame
