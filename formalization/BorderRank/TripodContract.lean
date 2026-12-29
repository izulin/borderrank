import BorderRank.TripodTable

/-! # A local tensor contraction and its coordinate formulas

The intermediate ports still have three independent arguments. All
incidence conditions refer to positions on one arm at a time. In
particular we must place all pieces of a special output at the same
position before applying the corresponding linear map.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace BorderRank.Tripod.Cycle
open Real Finset
universe u
variable {K : Type u} [Field K] {R S : Type} {d e : R → ℕ} {g : S → ℕ}
variable {I H A B C : Format} {m l J : ℕ}

def Agrees (p : S → ℝ) (a : ℝ) (x y : Labels g) := ∀ i, p i = a → x i = y i

/-- A local deterministic map of inputs to the labels contracted against a bundle. -/
def Local (x : R → ℝ) (y : S → ℝ) (f : Labels e → Labels g → Labels d) :=
  ∀ i a b u v, a i = b i → Agrees y (x i) u v → f a u i = f b v i

/-- A product of three local linear maps delivering a tensor factor
in format I. -/
structure Outlet (K : Type u) {S : Type} (g : S → ℕ) (I : Format) where
  x : I.X → Labels g → K
  y : I.Y → Labels g → K
  z : I.Z → Labels g → K

def Outlet.At (P : Outlet K g I) (x y : S → ℝ) (a b : ℝ) :=
  (∀ i v w, Agrees x a v w → P.x i v = P.x i w) ∧
  (∀ i v w, Agrees y b v w → P.y i v = P.y i w) ∧
  (∀ i v w, Agrees y b v w → P.z i v = P.z i w)

def Outlet.value (P : Outlet K g I) (a b c : Labels g) : Coeff K I :=
  fun i j k => P.x i a * P.y j b * P.z k c

def times (u : Coeff K A) (v : Coeff K B) : Coeff K (A.prod B) :=
  fun i j k => u i.1 j.1 k.1 * v i.2 j.2 k.2

/-- A local tip operation on two outputs. -/
def Tip (merge : Coeff K A → Coeff K B → Coeff K C) :=
  ∃ f : Maps K (A.prod B) C, ∀ u v, merge u v = f.act (times u v)

theorem tip_times : Tip (times (K:=K) (A:=A) (B:=B)) := by
  refine ⟨⟨point,point,point⟩,?_⟩
  intro u v
  funext i j k
  simp [Maps.act]

def omitUnit (u : Coeff K (unitTensor K 1).shape) (v : Coeff K B) : Coeff K B :=
  fun i j k => u 0 0 0 * v i j k

theorem tip_omit : Tip (omitUnit (K:=K) (B:=B)) := by
  refine ⟨⟨fun i => point (0,i),fun j => point (0,j),fun k => point (0,k)⟩,?_⟩
  intro u v
  funext i j k
  simp only [Maps.act]
  erw [point_sum,point_sum,point_sum]
  rfl

/-- Contract two placed arrays. Two additional output factors can be
delivered from arbitrary sites and an arbitrary linear map is allowed
at each tip. -/
def attach [Fintype S] [DecidableEq S] (D : Bundle K d) (U : Bundle K g)
    (f : Labels e → Labels g → Labels d) (P : Outlet K g I) (M : Outlet K g H)
    (merge : Coeff K U.I → Coeff K (D.I.prod (I.prod H)) → Coeff K C) : Bundle K e where
  I := C
  val x y z i j k := ∑ a, ∑ b, ∑ c, merge (U.val a b c)
    (times (D.val (f x a) (f y b) (f z c)) (times (P.value a b c) (M.value a b c))) i j k

abbrev constDepth (m l : ℕ) : Pieces m → ℕ := fun _ => l

variable {slot : Copy m → R}
def route (pull : Pull d e m l slot) (x : Labels e) (v : Tape m l) :=
  pull.equiv (x,(packet m l v).1)

def fstOut (P : Formula K m l I) : Outlet K (constDepth m l) I where
  x i v := P.x i (packet m l v).2.1
  y j v := P.y j (packet m l v).2.1
  z k v := P.z k (packet m l v).2.1

def sndOut (P : Formula K m l I) : Outlet K (constDepth m l) I where
  x i v := P.x i (packet m l v).2.2
  y j v := P.y j (packet m l v).2.2
  z k v := P.z k (packet m l v).2.2

theorem local_route (pull : Pull d e m l slot) (x : R → ℝ) (a b : ℝ) :
    Local (e:=e) (d:=d) (g:=constDepth m l) x (sites (x ∘ slot) a b) (route pull) := by
  intro i q r u v eq agree
  apply pull.locality _ _ _ eq
  intro k hk
  apply agree (k.1,k.2.succ.succ)
  rw [sites_later]
  exact congrArg x hk

theorem fst_eq (x : Copy m → ℝ) (a b : ℝ) {u v : Labels (constDepth m l)}
    (agree : Agrees (sites x a b) a u v) : (packet m l u).2.1 = (packet m l v).2.1 :=
  congrArg (combine m l) (funext fun k => agree (k,0) (sites_zero x a b k))

theorem snd_eq (x : Copy m → ℝ) (a b : ℝ) {u v : Labels (constDepth m l)}
    (agree : Agrees (sites x a b) b u v) : (packet m l u).2.2 = (packet m l v).2.2 :=
  congrArg (combine m l) (funext fun k => agree (k,1) (sites_one x a b k))

theorem local_fst (x : Copy m → ℝ) (E : Ends) (P : Formula K m l I) :
    (fstOut P).At (sites x E.xp E.xm) (sites x E.yp E.ym) E.xp E.yp :=
  ⟨fun i _ _ e => congrArg (P.x i) (fst_eq _ _ _ e),
    fun i _ _ e => congrArg (P.y i) (fst_eq _ _ _ e),
    fun i _ _ e => congrArg (P.z i) (fst_eq _ _ _ e)⟩

theorem local_snd (x : Copy m → ℝ) (E : Ends) (P : Formula K m l I) :
    (sndOut P).At (sites x E.xp E.xm) (sites x E.yp E.ym) E.xm E.ym :=
  ⟨fun i _ _ e => congrArg (P.x i) (snd_eq _ _ _ e),
    fun i _ _ e => congrArg (P.y i) (snd_eq _ _ _ e),
    fun i _ _ e => congrArg (P.z i) (snd_eq _ _ _ e)⟩

private theorem match_sum (p : Equiv.Perm (Pieces m)) (a : Tape m l)
    (f : Tape m l → Tape m l → K) :
    ∑ b, ∑ c, (if b = permute l p a ∧ c = b then 1 else 0) * f b c =
      f (permute l p a) (permute l p a) := by
  simp [ite_and,ite_mul]

private theorem mixed_sum (D : Bundle K d) (pull : Pull d e m l slot)
    (P : Formula K m l I) (M : Formula K m l H)
    (p q : Equiv.Perm (Pieces m)) (x y z : Labels e) (i j k) :
    (mixed D pull P M p q).val x y z i j k =
      ∑ a : Tape m l, ∑ b : Tape m l, ∑ c : Tape m l,
        (if b = permute l (p.symm.trans q) a ∧ c = b then 1 else 0) *
        times (D.val (route pull x a) (route pull y b) (route pull z c))
          (times ((fstOut P).value a b c) ((sndOut M).value a b c)) i j k := by
  simp_rw [match_sum (p.symm.trans q)]
  rw [← Equiv.sum_comp (permute l p)]
  apply Fintype.sum_congr
  intro v
  have eq : permute l (p.symm.trans q) (permute l p v) = permute l q v := by
    funext i
    simp [permute]
  rw [eq]
  rfl

theorem mixed_attach (D : Bundle K d) (pull : Pull d e m l slot)
    (P : Formula K m l I) (M : Formula K m l H)
    (p q : Equiv.Perm (Pieces m)) :
    mixed D pull P M p q = attach D (bare K l p q) (route pull)
      (fstOut P) (sndOut M) omitUnit := by
  apply congrArg (Bundle.mk (D.I.prod (I.prod H)))
  funext x y z i j k
  refine (mixed_sum D pull P M p q x y z i j k).trans ?_
  simp [omitUnit,bare,matchArray,point]

theorem full_attach (D : Bundle K d) (pull : Pull d e m l slot)
    (P : Formula K m l I) (M : Formula K m l H)
    (p : Fin J → Equiv.Perm (Pieces m)) :
    full D pull P M p = attach D (panel K l p) (route pull)
      (fstOut P) (sndOut M) times := by
  apply congrArg (Bundle.mk ((unitTensor K J).shape.prod (D.I.prod (I.prod H))))
  funext x y z i j k
  by_cases eq : j.1=k.1
  · simp only [ite_eq_left eq]
    refine (mixed_sum D pull P M (p i.1) (p j.1) x y z i.2 j.2 k.2).trans ?_
    simp [times,panel,eq]
  · simp [times,panel,eq]

end BorderRank.Tripod.Cycle
