import BorderRank.ExceptionalMove
import BorderRank.TripodPacking

/-! # Collecting the returns at different widths

Vary only the zeroth log side. The prices of the two incident legs
then grow faster than the scalar cost of the corresponding copy
index. Use the nested-copy inequality at these widths. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace BorderRank.Exceptional.Stop
open Tripod Tripod.Walk Tripod.Capped Real Steering Finset
universe u
variable {K : Type u} [Field K] [Infinite K] {h : Arms}
  {s : Contact K h} {c q : Triple} {a w : Size} {v : ℝ} {o : Leg} {N S : ℕ}

def output (c : Triple) (w : Size) : Size := fun i => dim w i * roundCap c i

theorem common (S : Fin N → ℕ) (a : Fin N → Size) (c q : Fin N → Triple)
    (length : ∀ i, a i 0+a i 1+a i 2 ≤ S i)
    (ok : ∀ i, Yield s (c i) (q i) (a i) ⟨o,0⟩ v) :
    ∃ (w : Size) (T : Fin N → Tensor K), Positive w ∧
      (∀ i, batch (S i) (wire K w) ⊵ T i) ∧
      (∀ i, (T i).shape = box (output (c i) w)) ∧
      (∀ i, v*exp (rate h (q i)) * Walk.cost h (dim w) / 2 ≤ s.f (T i)) := by
  unfold Yield at ok
  choose n pn bound using ok
  let w : Size := fun _ => ∏ i, n i
  have pw : Positive w := fun _ => prod_pos fun i _ => pn i
  let D (i : Fin N) := (node K (a i) w o).prod (unitTensor K 1)
  choose m hm using fun i => s.phi_half (D i) (output (c i) w)
  refine ⟨w,fun i => (D i).image (m i),pw,?_,fun i => rfl,?_⟩
  · intro i
    have he : batch (S i) (wire K w) ⊵ D i :=
      ((poly_start K (a i) o (length i)).right (wire K w)).trans
        ((Deg.unone _).trans (Deg.swap _ _))
    exact he.map (m i)
  intro i
  have rw' : clears (n i) w := fun _ => dvd_prod_of_mem n (mem_univ i)
  have rd (k : Leg) : n i ∣ dim w k := by
    rcases leg_cases k with rfl|rfl|rfl <;> norm_num [dim] <;>
      exact dvd_mul_of_dvd_left (rw' 0) _
  have rb : clears (n i) (output (c i) w) := fun k => dvd_mul_of_dvd_left (rd k) _
  have pb : Positive (output (c i) w) :=
    fun k => Nat.mul_pos (dim_pos pw k) (roundCap_pos _ k)
  have fit : Fits (c i) ⟨o,0⟩ w (output (c i) w) := by
    intro k
    rcases leg_cases k with rfl|rfl|rfl <;> norm_num [legs,output]
  have he := bound i w _ pw pb rw' rb fit
  rw [normalizedPhi,div_mul_eq_mul_div,le_div_iff₀ (cost_pos h pb)] at he
  have ec : Walk.cost h (output (c i) w) = Walk.cost h (dim w)*Walk.cost h (roundCap (c i)) :=
    cost_mul _ _ _
  rw [ec,← mul_assoc] at he
  have hu := le_of_mul_le_mul_right he (cost_pos h (roundCap_pos _))
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [mul_comm _ (2:ℝ)]
  exact hu.trans (hm i)

def cap (ell : ℝ) (q : Triple) : Triple := fun i => legs q i + ell

def dimension (w : Size) (ell : ℝ) (q : Triple) (i : Leg) (g : ℝ) :=
  (dim w i:ℝ)^g * exp ((cap ell q i + 1)*g)

theorem dim_bound {ell g : ℝ} (hg : 0 < g) (i : Leg)
    (hc : 0 ≤ cap ell q i) :
    (output (cap ell q) w i:ℝ)^g ≤ dimension w ell q i g := by
  have he : (roundCap (cap ell q) i:ℝ) ≤ exp (cap ell q i + 1) := by
    have p := one_le_exp_iff.mpr hc
    have u := Nat.ceil_lt_add_one (exp_pos (cap ell q i)).le
    rw [exp_add]
    unfold roundCap
    nlinarith only [p,u,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (cap ell q i)).le]
  rw [output,Nat.cast_mul,mul_rpow (by positivity) (by positivity),dimension,exp_mul]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) he hg.le) (by positivity)

variable {ell : ℝ}

def ratio (ell v : ℝ) := 2*exp (2*(ell+1))/v

theorem bulk (h : Arms) (p : 0 < v) (l : 0 ≤ ell) (w : Size) (q : Triple) :
    dimension w ell q 0 h.X * dimension w ell q 1 h.Y * dimension w ell q 2 h.Z ≤
      ratio ell v * (v*exp (rate h q) * Walk.cost h (dim w) / 2) := by
  have he : (cap ell q 0+1)*h.X + (cap ell q 1+1)*h.Y + (cap ell q 2+1)*h.Z ≤
      2*(ell+1) + rate h q := by
    unfold cap rate Walk.price
    linarith only [l,mul_le_mul_of_nonneg_left h.length_le (show 0 ≤ ell+1 by linarith)]
  calc
    _ = exp ((cap ell q 0+1)*h.X + (cap ell q 1+1)*h.Y + (cap ell q 2+1)*h.Z) *
        Walk.cost h (dim w) := by unfold dimension Walk.cost; rw [exp_add,exp_add];ring
    _ ≤ exp (2*(ell+1)+rate h q)*Walk.cost h (dim w) :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (by unfold Walk.cost;positivity)
    _ = _ := by rw [exp_add,ratio];field_simp

theorem spaced {g d : ℝ} {i : Leg} {y : Fin N → Triple} (w : Size)
    (pv : 0 < v) (pw : Positive w) (hd : 0 ≤ d)
    (u : ∀ r l : Fin N, r.val = l.val+1 → rate h (y r) = rate h (y l)+(h.Y+h.Z)*d)
    (l : ∀ r l : Fin N, r.val = l.val+1 → legs (y r) i = legs (y l) i+d)
    (hu : 16*ratio ell v ≤ exp (g*(1-(h.Y+h.Z))*d)) :
    Sharing.Weighted (ratio ell v) g
      (fun t => v*exp (rate h (y t)) * Walk.cost h (dim w) / 2)
      (fun t => dimension w ell (y t) i g) := by
  intro r j he
  have hg := cost_pos h (dim_pos pw)
  dsimp only
  have eq : v*exp (rate h (y r))*Walk.cost h (dim w)/2 /
      (v*exp (rate h (y j))*Walk.cost h (dim w)/2) = exp ((h.Y+h.Z)*d) := by
    rw [u _ _ he,exp_add];field_simp
  have hY := h.Ypos
  have hZ := h.Zpos
  rw [eq,max_eq_right (one_le_exp_iff.mpr (by positivity)),← exp_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    (show 0 ≤ dimension w ell (y j) i g by unfold dimension;positivity))
  unfold dimension cap
  rw [l r j he,← exp_add,mul_left_comm _ ((dim w i:ℝ)^g),← exp_add]
  exact le_of_eq (by ring_nf)

theorem collect {y : Fin N → Triple} {L d : ℝ}
    (pv : 0 < v) (pl : 0 < L) (he : 0 ≤ ell) (hd : 0 ≤ d)
    (hY : 16*ratio ell v ≤ exp (h.Y*(1-(h.Y+h.Z))*d))
    (hZ : 16*ratio ell v ≤ exp (h.Z*(1-(h.Y+h.Z))*d))
    (hu : ∀ i k, 0 ≤ cap ell (y i) k)
    (h0 : ∀ i j : Fin N, i.val = j.val+1 → y i 0 = y j 0 + d)
    (h1 : ∀ i j : Fin N, y i 1 = y j 1)
    (h2 : ∀ i j : Fin N, y i 2 = y j 2)
    (hw : ∀ i, ∃ a : Size, (a 0:ℝ)+a 1+a 2 ≤ L * exp (rate h (y i)) ∧
      Yield s (cap ell (y i)) (y i) a ⟨o,0⟩ v) :
    (N:ℝ) * v ≤ 8*L := by
  choose a ha ok using hw
  let S (i) := a i 0+a i 1+a i 2
  obtain ⟨w,T,pw,hs,ht,hp⟩ := common S a _ _ (fun i => le_rfl) ok
  let z (i) := v * exp (rate h (y i)) * Walk.cost h (dim w)/2
  let D k g (i) := dimension w ell (y i) k g
  have pc := cost_pos h (dim_pos pw)
  have pz (i) : 0 < z i := by unfold z; positivity
  have hr (i j : Fin N) (hij : i.val = j.val+1) :
      rate h (y i) = rate h (y j)+(h.Y+h.Z)*d := by
    norm_num [rate,Walk.price,legs,h0 _ _ hij,h1 i j,h2 i j]
    ring
  have u := Sharing.share s (wire K w) T S z (D 0 h.X) (D 1 h.Y) (D 2 h.Z) (ratio ell v)
    hs hp pz
    (fun i => by rw [ht,show Fintype.card (box (output (cap ell (y i)) w)).X = _ from
                       Fintype.card_fin _]; exact dim_bound h.Xpos 0 (hu i _))
    (fun i => by rw [ht,show Fintype.card (box (output (cap ell (y i)) w)).Y = _ from
                       Fintype.card_fin _]; exact dim_bound h.Ypos 1 (hu i _))
    (fun i => by rw [ht,show Fintype.card (box (output (cap ell (y i)) w)).Z = _ from
                       Fintype.card_fin _]; exact dim_bound h.Zpos 2 (hu i _))
    (fun _ => bulk h pv he _ _)
    (spaced w pv pw hd hr (by intro i j e; norm_num [legs,h0 i j e,h2 i j]; ring) hY)
    (spaced w pv pw hd hr (by intro i j e; norm_num [legs,h0 i j e,h1 i j]; ring) hZ)
  rw [← wire_price s pw] at u
  have v₀ (i : Fin N) : v ≤ z i / (S i * Walk.cost h (dim w)) * (2*L) := by
    have px : 0 < (S i:ℝ) * Walk.cost h (dim w) := by
      rw [wire_price s pw,← s.copies]
      exact (pz i).trans_le ((hp i).trans (s.mono (hs i)))
    rw [div_mul_eq_mul_div,le_div_iff₀ px]
    have bound : (S i:ℝ) ≤ L * exp (rate h (y i)) := by
      simpa only [S,Nat.cast_add] using ha i
    unfold z
    linarith only [mul_le_mul_of_nonneg_right bound (mul_pos pv pc).le]
  have v₁ := sum_le_sum (s:=univ) (fun i _ => v₀ i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul] at v₁
  exact v₁.trans ((mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ 2*L)).trans (by linarith))

end BorderRank.Exceptional.Stop
