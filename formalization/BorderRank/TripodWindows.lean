import BorderRank.TripodPlacement

/-!
# Appendix A. Windows for all later moves

At one level a finite set records the groups still to process. The
radius of each such group includes the current step and the entire
tail. Each processed group keeps only the tail.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BorderRank.Tripod.Cycle
open Real Finset
universe u
variable {K : Type u} [Field K] {h : Arms} {s : Contact K h}
variable {R : Type} [DecidableEq R] {m l n J : ℕ} {g : ℝ} {r : R} {f : Finset R}

abbrev Index (R : Type) (m : ℕ) := R × Copy m

def depth (l n : ℕ) (f : Finset R) (k : Index R m) := if k.1 ∈ f then l+n else n
def rad (g : ℝ) (f : Finset R) (k : Index R m) :=
  if k.1 ∈ f then g + g/2047 else g/2047

structure Valid (g : ℝ) (f : Finset R) (a : Index R m → ℝ) : Prop where
  low : ∀ k, 0.9999 ≤ a k - rad g f k
  high : ∀ k, a k ≤ 1
  shared : ∀ r ∈ f, ∃ y, ∀ c, a (r,c) = y

def Future {I : Type} (a d x : I → ℝ) := ∀ k, a k - d k ≤ x k ∧ x k ≤ a k

theorem Valid.inside {a x : Index R m → ℝ} (v : Valid g f a)
    (h : Future a (rad g f) x) : Inside x := by
  intro i
  exact ⟨lt_of_lt_of_le (by norm_num) ((v.low i).trans (h i).1),(h i).2.trans (v.high i)⟩

def adjust (g : ℝ) (a : Index R m → ℝ) (r : R) (u : Copy m → Bool)
    (k : Index R m) := if k.1 = r then loc (a k) g (u k.2) else a k

theorem adjust_valid {a : Index R m → ℝ} (hg : 0 ≤ g)
    (v : Valid g (insert r f) a) (hr : r ∉ f) (u : Copy m → Bool) :
    Valid g f (adjust g a r u) := by
  constructor
  · rintro ⟨b,c⟩
    have lo := v.low (b,c)
    by_cases e : b=r
    · subst b
      simp [rad,hr,adjust,loc] at lo ⊢
      split <;> linarith
    · simpa [rad,e,adjust] using lo
  · intro k
    have hi := v.high k
    unfold adjust loc
    split_ifs <;> linarith
  · intro b hb
    obtain ⟨y,hy⟩ := v.shared b (mem_insert_of_mem hb)
    have e : b ≠ r := fun h => hr (h ▸ hb)
    exact ⟨y,fun c => by simp [adjust,e,hy]⟩

theorem future_before {a x : Index R m → ℝ} (hg : 0 ≤ g)
    (hr : r ∉ f) (u : Copy m → Bool)
    (hx : Future (adjust g a r u) (rad g f) x) : Future a (rad g (insert r f)) x := by
  rintro ⟨b,c⟩
  have lo := hx (b,c)
  by_cases e : b=r
  · subst b
    simp [rad,hr,adjust,loc] at lo ⊢
    split at lo <;> constructor <;> linarith
  · simpa [rad,e,adjust] using lo

theorem selected {a x : Index R m → ℝ} {b : ℝ}
    (hr : r ∉ f) (u : Copy m → Bool) (eq : ∀ c, a (r,c) = b)
    (hx : Future (adjust g a r u) (rad g f) x) (c : Copy m) :
    loc b g (u c)-g/2047 ≤ x (r,c) ∧ x (r,c) ≤ loc b g (u c) := by
  simpa [adjust,rad,hr,eq] using hx (r,c)

def stay (m : ℕ) : Copy m → Bool := fun _ => false

def path (u v : Row) (c : Copy m) : Bool :=
  inside (v c.1.val - u c.1.val) c.2.succ.succ

def selectedSites (x : Index R m → ℝ) (r : R) (a b : ℝ) :=
  sites (fun c => x (r,c)) a b

omit [DecidableEq R] in
theorem endpoints_inside {a b : ℝ} {x : Index R m → ℝ} (r : R)
    (hx : Inside x) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) :
    Inside (selectedSites x r a b) := by
  rintro ⟨c,k⟩
  unfold selectedSites
  refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) k
  · rw [sites_zero]; exact ha
  · rw [show (0 : Fin 22).succ = (1:Site) from rfl,sites_one]; exact hb
  · rw [sites_later]; exact hx _

theorem selected_full {a x : Index R m → ℝ} {b : ℝ} (hg : 0 ≤ g)
    (hr : r ∉ f) (eq : ∀ c, a (r,c) = b)
    (hx : Future (adjust g a r (stay m)) (rad g f) x) (k : Pieces m) :
    b-g/2047 ≤ selectedSites x r b b k ∧ selectedSites x r b b k ≤ b := by
  obtain ⟨c,k⟩ := k
  unfold selectedSites
  refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) k
  · rw [sites_zero]; constructor <;> linarith
  · rw [show (0 : Fin 22).succ = (1:Site) from rfl,sites_one]; constructor <;> linarith
  · rw [sites_later]; exact selected hr (stay m) eq hx (c,i)

theorem selected_mixed {a x : Index R m → ℝ} {b : ℝ} (hg : 0 ≤ g)
    (hr : r ∉ f) (eq : ∀ c, a (r,c) = b) (u v : Row)
    (hx : Future (adjust g a r (path u v)) (rad g f) x) :
    Near b g u v (selectedSites x r (b-g) b) (selectedSites x r b (b-g)) := by
  unfold selectedSites
  constructor
  · intro c k
    refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) k
    · simp [xMove,sites_zero,loc]; linarith
    · rw [show (0 : Fin 22).succ = (1:Site) from rfl]
      simp [xMove,sites_one,in_one,loc]; linarith
    · have ne : i.succ.succ ≠ (0:Site) := Fin.succ_ne_zero _
      simp only [sites_later,xMove,beq_eq_false_iff_ne.mpr ne,Bool.false_or]
      exact selected hr (path u v) eq hx (c,i)
  · intro c k
    refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) k
    · simp [yMove,sites_zero,in_zero,loc]; linarith
    · rw [show (0 : Fin 22).succ = (1:Site) from rfl]
      simp [yMove,sites_one,loc]; linarith
    · have ne : i.succ.succ ≠ (1:Site) := by
        change i.succ.succ ≠ (0:Fin 22).succ
        exact fun e => Fin.succ_ne_zero i (Fin.succ_injective _ e)
      simp only [sites_later,yMove,beq_eq_false_iff_ne.mpr ne,Bool.false_or]
      exact selected hr (path u v) eq hx (c,i)
  · exact sites_zero _ _ _
  · exact sites_zero _ _ _
  · exact sites_one _ _ _
  · exact sites_one _ _ _

variable [Fintype R]

/-- The cost bound is required for all subsequent placements of the ordinary slots. -/
def Budget {R : Type} [Fintype R] [DecidableEq R] {d : R → ℕ} (z : Placement s)
    (D : Bundle K d) (a t : R → ℝ) (b : ℝ) :=
  ∀ x, Future a t x → z.quote D x ≤ b

variable (z : Placement s)
variable {a : Index R m → ℝ} {b : ℝ}
variable {D : Bundle K (depth (m:=m) l n (insert r f))}
variable {pull : Pull (depth l n (insert r f)) (depth l n f) m l (fun c => (r,c))}

theorem full_budget (mp : 0 < m) (hu : h.t ≤ h.u) (hv : h.t ≤ h.v)
    (hg : 0 < gamma h l) (hu' : gamma h l ≤ 0.0001)
    (scale : (l:ℝ)*h.sigma*gamma h l^2 = 1)
    (hj : (J:ℝ) = bits (m/2)) (hr : r ∉ f)
    (valid : Valid (gamma h l) (insert r f) a)
    (bd : Budget z D a (rad (gamma h l) (insert r f)) b)
    (A : Aux s m l)
    (P : Formula K m l A.plus.shape) (M : Formula K m l A.minus.shape)
    (lp : P.act (unitTensor K (2^(m*l))).val = A.plus.val)
    (lm : M.act (unitTensor K (2^(m*l))).val = A.minus.val)
    (p : Fin J → Equiv.Perm (Pieces m)) :
    Budget z (full D pull P M p) (adjust (gamma h l) a r (stay m))
      (rad (gamma h l) f) (b + 2*m*(l:ℝ) + 0.3795*m) := by
  intro x hx
  have jp : 0 < J := by exact_mod_cast (show 0 < (J:ℝ) by rw [hj]; exact bits_pos _)
  obtain ⟨y,hy⟩ := valid.shared r (by simp)
  let c : Copy m := (⟨0,mp⟩,0)
  have low := valid.low (r,c)
  have high := valid.high (r,c)
  simp only [hy,rad,mem_insert_self,ite_true] at low high
  have old := future_before hg.le hr _ hx
  have xi := valid.inside old
  have hi := z.register_cost D pull P M p x y jp mp xi
    (endpoints_inside r xi (a:=y) (b:=y) ⟨by linarith,high⟩ ⟨by linarith,high⟩)
  rw [Tensor.image,Tensor.image,lp,lm] at hi
  have fee := fee_bound z hu hv l p hj (a:=y) (by linarith) high hu' scale
    (selectedSites x r y y) (selected_full hg.le hr hy hx)
  exact hi.trans (by
    change _ + _ + _ + z.fee l p (selectedSites x r y y) ≤ _
    linarith only [fee,bd x old,common_cost A high])

def row (w : ℕ → Fin J → Site) (i : Fin J) : Row := fun a => w a i

theorem mixed_budget (mp : 0 < m)
    (hg : 0 < gamma h l) (scale : (l:ℝ)*h.sigma*gamma h l^2 = 1) (hr : r ∉ f)
    (valid : Valid (gamma h l) (insert r f) a)
    (bd : Budget z D a (rad (gamma h l) (insert r f)) b)
    (A : Aux s m l)
    (P : Formula K m l A.plus.shape) (M : Formula K m l A.minus.shape)
    (lp : P.act (unitTensor K (2^(m*l))).val = A.plus.val)
    (lm : M.act (unitTensor K (2^(m*l))).val = A.minus.val)
    (w : ℕ → Fin J → Site) (i j : Fin J) :
    Budget z (mixed D pull P M (shiftAt (row w i)) (shiftAt (row w j)))
      (adjust (gamma h l) a r (path (row w i) (row w j)))
      (rad (gamma h l) f) (b + 2*m*(l:ℝ) + mixedCharge m (agreements m w i j)) := by
  intro x hx
  obtain ⟨y,hy⟩ := valid.shared r (by simp)
  let c : Copy m := (⟨0,mp⟩,0)
  have low := valid.low (r,c)
  have high := valid.high (r,c)
  simp only [hy,rad,mem_insert_self,ite_true] at low high
  have old := future_before hg.le hr _ hx
  have xi := valid.inside old
  have yi : 0 < y ∧ y ≤ 1 := ⟨by linarith,high⟩
  have gi : 0 < y-gamma h l ∧ y-gamma h l ≤ 1 := ⟨by linarith,by linarith⟩
  have hi := z.match_cost D pull P M (shiftAt (row w i)) (shiftAt (row w j)) x
    (crossed y (gamma h l)) mp xi (endpoints_inside r xi gi yi) (endpoints_inside r xi yi gi)
  rw [Tensor.image,Tensor.image,lp,lm] at hi
  have near := selected_mixed hg.le hr hy (row w i) (row w j) hx
  have fee := mixed_residual h scale hg.le (s:=y) (by linarith) w i j near
  apply hi.trans
  change _ + _ + _ + charge h l (stepArrow (row w i) (row w j))
    (selectedSites x r (y-gamma h l) y) (selectedSites x r y (y-gamma h l)) ≤ _
  unfold row mixedCharge
  linarith only [fee,bd x old,crossed_cost A high hg]

end BorderRank.Tripod.Cycle
