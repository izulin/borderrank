import BorderRank.SteeringShapeRestore

/-! Uniform terminal scale and tensor budget. The only threshold theorem
used by this construction is given explicitly by the Thin hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Steering.Frame.Shape
open Real ThinMatmul.Border GoodPath GoodPath.Shape
universe u
variable {F : Type u} [Field F] {g : Direction} {S : Schedule}
    {n k₀ d : ℕ} {p : Clock.Route n k₀} {L Q : ℝ} {X : Triple}

def chosen (c : ℝ) := max (Direction.d' c) ⌈Frame.cost (Move.rate (c/8)/2)⌉₊

def price (c Q L : ℝ) :=
  extra c Q L * (stock (⌈Direction.B' c + 48 + 12*pBound c⌉₊ + 8) *
    (⌊exp (chosen c)⌋₊ * (2*(1+2)))^3)

theorem money (g : Direction) : Test g.κ (chosen g.c) :=
  ⟨g.κ_pos,g.dmin_ge.trans (le_max_left _ _),(Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right (Direction.d' g.c) ⌈Frame.cost g.κ⌉₊))⟩

theorem terminal_many (thin : Thin F Q g.c) (hq : 1 ≤ Q)
    (hk : g.kmin ≤ k₀) (hd : g.dmin ≤ d) (t : Test g.κ d)
    (b : GoodPath.Shape.Build g p S d g.Bmin (Clock.R k₀ * log 2) g.δmax)
    (hn : 2*Clock.R k₀ ≤ n) (sp : Split X g n k₀ (deviation g.c) L)
    {A : Frame d (p.k p.N)} (h : A.Valid (p.first p.N) (Clock.R (p.k p.N)))
    {G : Goal F} (ok : G.ok=collect (Clock.R k₀) (block F X k₀) (extra g.c Q L)) :
    proves G A (beginJob ((plan b (g.kmin_ge.trans hk)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num : (1:ℝ) < 2)).le)
      g.δmax_pos.le).origin p.N le_rfl) (b.start p.N) (survival S 0 p.N)) := by
  have hh := g.kmin_ge.trans hk
  have hs : 0 ≤ (Clock.R k₀:ℝ)*log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num : (1:ℝ) < 2)).le
  have hg : Large g d (p.k p.N) := by rw [p.endStage];exact (g.large_bounds hk hd).1
  have hj : Clock.R (p.k p.N) ≤ d+p.first p.N := by
    rw [p.endStage,Clock.Route.first,p.stop];omega
  have ha := b.narrow p.N le_rfl
  rw [show p.u p.N = Clock.R (p.k p.N) by rw [p.stop,p.endStage]] at ha
  rw [← p.endStage] at ok sp
  apply collect_goal h ok
  intro x hx
  obtain ⟨hl,hp⟩ := has hx
  obtain ⟨acc,wt⟩ := required_in (plan b hh hs g.δmax_pos.le) (Nat.add_zero p.N) x.2 hp
  rw [b.rate] at wt
  rw [b.accept] at acc
  have hlegs := end_bound p hh acc
  rw [← p.endStage] at hlegs
  exact contribute thin hq t hg hj h ha wt hl.2.2.2 hlegs sp

theorem varied [Infinite F] (thin : Thin F Q g.c) (hq : 1 ≤ Q)
    (hk : g.kmin ≤ k₀) (hn : 2*Clock.R k₀ ≤ n)
    (sp : Split X g n k₀ (deviation g.c) L) :
    Ranked (price g.c Q L * 2^n) (matrix F ⌈exp (X 1)⌉₊ ⌈exp (X 2)⌉₊ ⌈exp (X 0)⌉₊) := by
  obtain ⟨p,first,more⟩ := Clock.route hn
  have hd : g.dmin ≤ chosen g.c := le_max_left _ _
  have hs : 0 ≤ (Clock.R k₀:ℝ)*log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num : (1:ℝ)<2)).le
  obtain ⟨S,⟨b⟩,success⟩ := GoodPath.Shape.success_exists g p hk hd le_rfl hs g.δmax_pos.le le_rfl
  let G : Goal F := ⟨radius g g.Bmin+8,collect (Clock.R k₀) (block F X k₀) (extra g.c Q L)⟩
  have h := g.kmin_ge.trans hk
  have t : Test S.κ (chosen g.c) := by rw [b.rate]; exact money g
  obtain ⟨T,ok,rank⟩ := ship (G:=G) (plan b h hs g.δmax_pos.le) h t rfl first more
    (b.narrow _ (Nat.zero_le _)).1.size_eq success
    (fun A ha => terminal_many thin hq hk hd (money g) b hn sp ha rfl)
  have deg : Deg (copies (extra g.c Q L) T) (copies (Clock.R k₀^2200) (block F X k₀)) := ok
  have final := (Ranked.prod (m:=extra g.c Q L) (A:=diag F _) (Deg.refl _) rank).transfer
    (deg.trans (restore F X k₀))
  rw [← mul_assoc] at final
  exact final

theorem complete {c Q : ℝ} (_hc : 0 < c) (hQ : 1 ≤ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L → ∃ A : ℝ, ∃ k₀ : ℕ, 0 ≤ A ∧
      ∀ (F : Type u) [Field F] [Infinite F], Thin F Q c →
      ∀ (g : Direction), g.c = c → ∀ (n k : ℕ), k₀ ≤ k → 2*Clock.R k ≤ n →
      ∀ X : Triple, Split X g n k C L → ∃ r : ℕ, (r:ℝ) ≤ A*2^n ∧
        Ranked r (matrix F ⌈exp (X 1)⌉₊ ⌈exp (X 2)⌉₊ ⌈exp (X 0)⌉₊) := by
  refine ⟨deviation c,deviation_nonneg c,?_⟩
  intro L _
  refine ⟨price c Q L,Direction.k' c,Nat.cast_nonneg _,?_⟩
  intro F _ _ thin g he n k hk hn X sp
  subst c
  exact ⟨_,by push_cast;exact le_rfl,varied thin hQ hk hn sp⟩

end BorderRank.Steering.Frame.Shape
