import BorderRank.Auxiliary

/-! Rounding and price estimates for the auxiliary products. -/
noncomputable section
namespace BorderRank.Tripod
open Real Filter
set_option autoImplicit false
set_option maxHeartbeats 1450000
universe u
variable {K : Type u} [Field K] {h : Arms} {m l : ℕ}

theorem rounded_bounds {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    0 < rounded m a ∧ (m:ℝ)*a-1 ≤ logb 2 (rounded m a) ∧ logb 2 (rounded m a) ≤ m*a := by
  have e : (1:ℝ) ≤ bits (m*a) := Real.one_le_rpow (by norm_num) (by positivity)
  have p : 1 ≤ rounded m a := Nat.le_floor (by simpa using e)
  have p' : (1:ℝ) ≤ rounded m a := by exact_mod_cast p
  refine ⟨p, (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr ?_,
    (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr (Nat.floor_le (by positivity))⟩
  rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  change bits (m*a) / 2 ≤ (rounded m a : ℝ)
  have t : bits (m*a) < (rounded m a:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

theorem logb_pow_real {x : ℝ} (hx : 0 < x) (a : ℝ) :
    logb 2 (x^a) = a * logb 2 x := by
  unfold logb
  rw [Real.log_rpow hx,mul_div_assoc]

theorem aux_log (s : Contact K h) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    logb 2 (s.f (mm K a b c)) = (h.X+h.Z) * logb 2 a +
      (h.X+h.Y)*logb 2 b + (h.Y+h.Z)*logb 2 c := by
  rw [s.mm_price,logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),logb_pow_real (by positivity),
    logb_pow_real (by positivity),logb_pow_real (by positivity)]

def auxProduct (K : Type u) [Field K] (m : ℕ) (w x y z : ℝ) :=
  mm K (rounded m (w*(1-x)*(1-z))) (rounded m (w*(1-x)*(1-y))) (rounded m (w*(1-y)*(1-z)))

theorem aux_round (s : Contact K h) (m : ℕ) {x y z w : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x+y+z = 1) (hw : 0 < w) :
    let T := auxProduct K m w x y z
    0 < s.f T ∧ center h T = s.f T ∧
    (m:ℝ)*w*score h.X h.Y h.Z x y z - 3 ≤ logb 2 (s.f T) ∧
    logX T ≤ m*w*(1-x^2) ∧ logY T ≤ m*w*(1-y^2) ∧ logZ T ≤ m*w*(1-z^2) := by
  let a := rounded m (w*(1-x)*(1-z))
  let b := rounded m (w*(1-x)*(1-y))
  let c := rounded m (w*(1-y)*(1-z))
  have t : 0 < 1-x := by linarith
  have u : 0 < 1-y := by linarith
  have v : 0 < 1-z := by linarith
  obtain ⟨pa,la,ua⟩ := rounded_bounds (show 0 ≤ w*(1-x)*(1-z) by positivity) m
  obtain ⟨pb,lb,ub⟩ := rounded_bounds (show 0 ≤ w*(1-x)*(1-y) by positivity) m
  obtain ⟨pc,lc,uc⟩ := rounded_bounds (show 0 ≤ w*(1-y)*(1-z) by positivity) m
  have X := inverse_shape hs w
  have Y := inverse_shape (t := y) (u := x) (v := z) (by linarith) w
  have Z := inverse_shape (t := z) (u := x) (v := y) (by linarith) w
  refine ⟨s.mm_pos pa pb pc,s.mm_center pa pb pc,?_,?_,?_,?_⟩
  · rw [auxProduct,aux_log s pa pb pc]
    unfold score
    linarith only [mul_le_mul_of_nonneg_left la (add_pos h.Xpos h.Zpos).le,
      mul_le_mul_of_nonneg_left lb (add_pos h.Xpos h.Ypos).le,
      mul_le_mul_of_nonneg_left lc (add_pos h.Ypos h.Zpos).le,h.length_le,
      congrArg (fun r : ℝ => (m:ℝ)*h.X*r) X,congrArg (fun r : ℝ => (m:ℝ)*h.Y*r) Y,
      congrArg (fun r : ℝ => (m:ℝ)*h.Z*r) Z]
  · rw [logX,show Fintype.card (auxProduct K m w x y z).shape.X = a*b from
      by change Fintype.card (Fin a × Fin b) = a*b; simp,Nat.cast_mul,logb_mul
        (by exact_mod_cast pa.ne') (by exact_mod_cast pb.ne')]
    unfold a b
    linarith only [ua,ub,congrArg (fun r : ℝ => (m:ℝ)*r) X]
  · rw [logY,show Fintype.card (auxProduct K m w x y z).shape.Y = b*c from
      by change Fintype.card (Fin b × Fin c) = b*c; simp,Nat.cast_mul,logb_mul
        (by exact_mod_cast pb.ne') (by exact_mod_cast pc.ne')]
    unfold b c
    linarith only [ub,uc,congrArg (fun r : ℝ => (m:ℝ)*r) Y]
  · rw [logZ,show Fintype.card (auxProduct K m w x y z).shape.Z = a*c from
      by change Fintype.card (Fin a × Fin c) = a*c; simp,Nat.cast_mul,logb_mul
        (by exact_mod_cast pa.ne') (by exact_mod_cast pc.ne')]
    unfold a c
    linarith only [ua,uc,congrArg (fun r : ℝ => (m:ℝ)*r) Z]


def shift (h : Arms) (l : ℕ) := h.t*(1-h.t)*gamma h l/5

theorem gamma_sq (h : Arms) {l : ℕ} (hl : 1 ≤ h.sigma*l) :
    0 < gamma h l ∧ gamma h l ≤ 1 ∧ h.sigma*l*gamma h l^2 = 1 := by
  have a := Real.one_le_sqrt.mpr hl
  have h' : 0 < h.sigma*l := by linarith
  unfold gamma
  refine ⟨by positivity,(div_le_one (by positivity)).mpr a,?_⟩
  rw [div_pow,Real.sq_sqrt h'.le]
  rw [← mul_div_assoc,one_pow,mul_one,div_self h'.ne']

theorem shifts (h : Arms) {l : ℕ} (hl : 1 ≤ h.sigma*l) :
    0 < h.t+shift h l ∧ h.t+shift h l < 1 ∧
    0 < h.t-shift h l ∧ h.t-shift h l < 1 := by
  obtain ⟨p,q,_⟩ := gamma_sq h hl
  have a := h.tpos
  have b := h.tlt
  have u : 0 < 1-h.t := by linarith
  have c := mul_le_mul_of_nonneg_left q (show 0 ≤ h.t*(1-h.t) by positivity)
  have r : 0 < h.t*(1-h.t)*gamma h l := by positivity
  unfold shift
  exact ⟨by linarith, by nlinarith [sq_nonneg (1-h.t)],by nlinarith [sq_nonneg h.t],by linarith⟩

def scoreAt (h : Arms) (r : ℝ) := score h.X h.Y h.Z r (h.movedU r) (h.movedV r)

theorem shift_loss (h : Arms) {l : ℕ} (hl : 1 ≤ h.sigma*l) (r : ℝ)
    (he : (r-h.t)^2 = shift h l^2) :
    l - (l:ℝ)*scoreAt h r = 1/25 := by
  have a : 0 < 1-h.t := by linarith [h.tlt]
  have g := (gamma_sq h hl).2.2
  rw [scoreAt,h.loss,he]
  calc
    _ = h.sigma*l*gamma h l^2/25 := by unfold shift Arms.sigma; field_simp; ring
    _ = 1/25 := by rw [g]

theorem shift_gap (h : Arms) {l : ℕ} (hl : 1 ≤ h.sigma*l) :
    let p := h.t + shift h l
    let q := h.t - shift h l
    h.X*(l*(1-p^2)) + h.Y*(l*(1-(h.movedU q)^2)) +
      h.Z*(l*(1-(h.movedV q)^2)) ≤ (l:ℝ) - 4/(5*gamma h l) := by
  dsimp only
  obtain ⟨gp,_,ge⟩ := gamma_sq h hl
  have r := shift_loss h hl (h.t-shift h l) (by ring)
  have d : h.X*l*((h.t+shift h l)^2 - (h.t-shift h l)^2) = 4/(5*gamma h l) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold shift
    unfold Arms.sigma at ge
    linear_combination 4*ge
  unfold scoreAt score at r
  linarith only [d,r]

theorem shape_positive (h : Arms) {r : ℝ} (p : 0 < r) (q : r < 1) :
    0 < h.movedU r ∧ 0 < h.movedV r ∧ h.movedU r < 1 ∧ h.movedV r < 1 := by
  have a := sub_pos.mpr q
  have b := sub_pos.mpr h.tlt
  have x : 0 < h.movedU r := div_pos (mul_pos h.upos a) b
  have y : 0 < h.movedV r := div_pos (mul_pos h.vpos a) b
  exact ⟨x,y,by linarith [h.moved_sum r],by linarith [h.moved_sum r]⟩

theorem shifted_product (s : Contact K h) (hw : Exponent K)
    (hl : 1 ≤ h.sigma*l) (r : ℝ) (p : 0 < r) (q : r < 1)
    (he : (r-h.t)^2 = shift h l^2) :
    ∀ᶠ m : ℕ in atTop, ∃ T : Tensor K, Exact T (2^(m*l)) ∧ 0 < s.f T ∧
      center h T = s.f T ∧
      m*(l:ℝ)-0.04015*m < logb 2 (s.f T) ∧
      logX T ≤ m*(l:ℝ)*(1-r^2) ∧ logY T ≤ m*(l:ℝ)*(1-(h.movedU r)^2) ∧
      logZ T ≤ m*(l:ℝ)*(1-(h.movedV r)^2) := by
  let w := (l:ℝ) - 0.0001
  have h0 : l ≠ 0 := by intro e; simp [e] at hl; linarith
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have wp : 0 < w := by unfold w; linarith
  have wl : w < l := by unfold w; linarith
  obtain ⟨u,v,u',v'⟩ := shape_positive h p q
  filter_upwards [hw r _ _ w p u v (h.moved_sum r) wp l wl,
    eventually_ge_atTop 100000] with m hm hn
  have ge : (100000:ℝ) ≤ m := by exact_mod_cast hn
  obtain ⟨pos,ce,log,xx,yy,zz⟩ := aux_round s m p u v (h.moved_sum r) wp
  refine ⟨_,hm,pos,ce,?_,?_,?_,?_⟩
  · have e := shift_loss h hl r he
    have sc : scoreAt h r ≤ 1 := by
      apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < l)
      linarith
    apply lt_of_lt_of_le _ log
    change _ < _ * w * scoreAt h r - 3
    unfold w
    linarith only [ge,congrArg (fun x : ℝ => (m:ℝ)*x) e,
      mul_le_mul_of_nonneg_left sc (Nat.cast_nonneg (α := ℝ) m)]
  · exact xx.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left wl.le (by positivity)) (by nlinarith))
  · exact yy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left wl.le (by positivity)) (by nlinarith))
  · exact zz.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left wl.le (by positivity)) (by nlinarith))


theorem aux_scale (s : Contact K h) (hw : Exponent K) (hl : 1 ≤ h.sigma*l) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Aux s m l) := by
  obtain ⟨p,q,r,t⟩ := shifts h hl
  filter_upwards [shifted_product s hw hl _ p q (by ring),
    shifted_product s hw hl _ r t (by ring)] with m a b
  obtain ⟨P,e,f,g,i,j,_⟩ := a
  obtain ⟨M,k,o,u,v,_,y,z⟩ := b
  refine ⟨⟨P,M,e,k,f,o,g,u,by linarith only [i,v],?_⟩⟩
  have d := mul_le_mul_of_nonneg_left (shift_gap h hl) (Nat.cast_nonneg (α := ℝ) m)
  rw [mul_sub (m:ℝ) (l:ℝ),← mul_div_assoc,mul_comm (m:ℝ) 4] at d
  linarith only [d,mul_le_mul_of_nonneg_left j h.Xpos.le,
    mul_le_mul_of_nonneg_left y h.Ypos.le,mul_le_mul_of_nonneg_left z h.Zpos.le]

theorem aux_eventually (s : Contact K h) (hw : Exponent K) {D : ℝ} (hd : 1 ≤ D) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ j < k, Nonempty (Aux s m (lengthAt h.sigma D j)) := by
  apply (eventually_all_finite (Set.finite_Iio k)).mpr
  intro j _
  apply aux_scale s hw
  have t : firstLength h.sigma D ≤ lengthAt h.sigma D j := by
    unfold lengthAt
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have tt := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr t) h.sigma_pos.le
  apply le_trans _ tt
  nlinarith [(initial_length h hd).1]

end BorderRank.Tripod
