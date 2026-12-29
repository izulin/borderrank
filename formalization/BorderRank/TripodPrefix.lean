import BorderRank.TripodSlots

/-! At a common length l, compatible output indices are the union of
l disjoint blocks, one per remainder. Compressing each block divides
each output multiplicity by l. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace BorderRank.Tripod.Sharing
open Real Finset
universe u
variable {K : Type u} [Field K] {l l₁ l₂ l₃ : ℕ} {A B C : Format} {h : Arms}

def digits (d : l ∣ l₁) : Fin l₁ ≃ Fin (l₁/l) × Fin l :=
  pair (Nat.div_mul_cancel d).symm

theorem digits_mod (d : l ∣ l₁) (x : Fin l₁) : (digits d x).2.val = x.val % l :=
  pair_mod _ _

def part (T : Coeff K (frame3 l₁ l₂ l₃ A B C))
    (d₁ : l ∣ l₁) (d₂ : l ∣ l₂) (d₃ : l ∣ l₃) (a : Fin l) :
    Coeff K (frame3 l₁ l₂ l₃ A B C) :=
  fun i j k =>
    if (digits d₁ i.1).2 = a ∧ (digits d₂ j.1).2 = a ∧ (digits d₃ k.1).2 = a
    then T i j k else 0

theorem decompose (T : Coeff K (frame3 l₁ l₂ l₃ A B C))
    (d₁ : l ∣ l₁) (d₂ : l ∣ l₂) (d₃ : l ∣ l₃)
    (sup : ∀ i j k, ¬ (i.1.val % l = j.1.val % l ∧ j.1.val % l = k.1.val % l) → T i j k = 0) :
    T = ∑ a, part T d₁ d₂ d₃ a := by
  funext i j k
  simp only [Finset.sum_apply]
  rw [sum_eq_single ((digits d₁ i.1).2)]
  · unfold part
    split
    · rfl
    next bad =>
      apply sup
      intro e
      apply bad
      refine ⟨rfl,Fin.ext ?_,Fin.ext ?_⟩
      · rw [digits_mod,digits_mod,e.1]
      rw [digits_mod,digits_mod,e.1,e.2]
  · intro a _ ne
    exact ite_eq_right (fun eq => ne eq.1.symm)
  simp

theorem part_small (T : Coeff K (frame3 l₁ l₂ l₃ A B C))
    (d₁ : l ∣ l₁) (d₂ : l ∣ l₂) (d₃ : l ∣ l₃) (a : Fin l) :
    ∃ P : Coeff K (frame3 (l₁/l) (l₂/l) (l₃/l) A B C),
      (⟨_,P⟩ : Tensor K) ⊵ ⟨_,part T d₁ d₂ d₃ a⟩ := by
  let P : Coeff K (frame3 (l₁/l) (l₂/l) (l₃/l) A B C) :=
    fun i j k => T ((digits d₁).symm (i.1,a),i.2) ((digits d₂).symm (j.1,a),j.2)
      ((digits d₃).symm (k.1,a),k.2)
  refine ⟨P,Deg.exactImage
    ⟨fun i x => if (digits d₁ i.1).2 = a then point ((digits d₁ i.1).1,i.2) x else 0,
     fun j y => if (digits d₂ j.1).2 = a then point ((digits d₂ j.1).1,j.2) y else 0,
     fun k z => if (digits d₃ k.1).2 = a then point ((digits d₃ k.1).1,k.2) z else 0⟩ ?_⟩
  funext i j k
  by_cases x : (digits d₁ i.1).2 = a
  · by_cases y : (digits d₂ j.1).2 = a
    · by_cases z : (digits d₃ k.1).2 = a
      · simp only [Maps.act,x,y,z,part,ite_true,point_sum,true_and,P]
        congr 1
        · rw [← x]; simp
        · rw [← y]; simp
        · rw [← z]; simp
      simp [Maps.act,part,z]
    simp [Maps.act,part,y]
  simp [Maps.act,part,x]

theorem factor (H : ℝ) {a b : ℕ} (d : l ∣ a) (pl : 0 < l)
    {X : ℝ} (x : (b:ℝ)^H ≤ X) :
    ((↑(a/l*b) : ℝ)^H) ≤ ((a:ℝ)/l)^H * X := by
  have pl' : 0 < (l:ℝ) := by exact_mod_cast pl
  have e : (↑(a/l) : ℝ) = (a:ℝ)/l := by
    apply (eq_div_iff pl'.ne').mpr
    exact_mod_cast Nat.div_mul_cancel d
  rw [Nat.cast_mul,e,Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left x (by positivity)

theorem prefix_bound (s : Contact K h) (T : Coeff K (frame3 l₁ l₂ l₃ A B C))
    (d₁ : l ∣ l₁) (d₂ : l ∣ l₂) (d₃ : l ∣ l₃) (pl : 0 < l)
    (sup : ∀ i j k, ¬ (i.1.val % l = j.1.val % l ∧ j.1.val % l = k.1.val % l) → T i j k = 0)
    {X Y Z : ℝ}
    (x : (Fintype.card A.X : ℝ)^h.X ≤ X) (y : (Fintype.card B.Y : ℝ)^h.Y ≤ Y)
    (z : (Fintype.card C.Z : ℝ)^h.Z ≤ Z) :
    s.f ⟨_,T⟩ ≤ l * ((l₁:ℝ)/l)^h.X * ((l₂:ℝ)/l)^h.Y * ((l₃:ℝ)/l)^h.Z * (X*Y*Z) := by
  let U := ((l₁:ℝ)/l)^h.X * X * (((l₂:ℝ)/l)^h.Y * Y) * (((l₃:ℝ)/l)^h.Z * Z)
  have b (a : Fin l) : s.f ⟨_,part T d₁ d₂ d₃ a⟩ ≤ U := by
    obtain ⟨P,hP⟩ := part_small T d₁ d₂ d₃ a
    refine (s.mono hP).trans ((s.bound _).trans ?_)
    simp only [center,frame3,Fintype.card_prod,Fintype.card_fin]
    have px : 0 ≤ X := (Real.rpow_nonneg (by positivity) _).trans x
    have py : 0 ≤ Y := (Real.rpow_nonneg (by positivity) _).trans y
    exact mul_le_mul (mul_le_mul (factor h.X d₁ pl x) (factor h.Y d₂ pl y)
      (by positivity) (by positivity)) (factor h.Z d₃ pl z) (by positivity) (by positivity)
  calc
    _ = s.f ⟨_,∑ a,part T d₁ d₂ d₃ a⟩ := by rw [← decompose T d₁ d₂ d₃ sup]
    _ ≤ ∑ _ : Fin l,U := (s.sum_le _).trans (sum_le_sum fun a _ => b a)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,U]; ring

end BorderRank.Tripod.Sharing
