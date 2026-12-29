import BorderRank.SteeringBatches

/-!
Quantitative effect of a single sector. Its allocation depends on
the target wire budget B and its denominator product. Inflation by
k,l costs kl copies. In the stationary case k=d and l=e.
-/
set_option autoImplicit false
noncomputable section
namespace BorderRank.Steering
open ThinMatmul.Border
universe u
variable {H K P V J G M N k l : ℕ} {B : ℝ}

namespace Wedge
variable (f : Wedge)

theorem leaf (F : Type u) [Field F] [Infinite F]
    (hp : 10 ≤ P) (hlo : P ≤ f.d*f.e)
    (hk : P*(H+f.d*f.e) ≤ K) (hb : (P:ℝ)*(f.d*f.e:ℝ) ≤ B)
    (hg : G+f.d+f.e ≤ H)
    (hk' : 0 < k) (hl' : 0 < l) (h : f.fits G K M N k l)
    {S : Type} [Fintype S] (g : S → Band H 0) (hc : Farey.covers g f) (J : ℕ) :
    Deg (copies J (wired (f.allocation B) (sector F K g)))
      (copies (J/(k*l)) (wired (wire P B) (aux F M N))) := by
  choose idx hi using fun x : f.Grid G 0 =>
    hc (heldPoint hg x) (strict_slope hg x).1 (strict_slope hg x).2
  have sub : Deg (sector F K g) (sector F K (heldPoint hg)) := by
    refine Deg.select idx id id ?_
    intro x y z
    dsimp only [sector,id]
    rw [hi]
  have tr := sub.trans (translate F (f.spacing_lower K H) hg (f.channels_fit K H))
  have step := ((Deg.refl (diag F (k*l))).prod tr).trans ((Deg.unassoc ..).trans
    ((f.restore F hk' hl' h).keep _))
  exact (groups _ (Nat.div_mul_le_self _ _)).trans
    (independently _ (wires step (f.enough hp hlo hk hb)))

theorem standard (F : Type u) [Field F] [Infinite F] (J : ℕ)
    (hp : 10 ≤ P) (hH : 10*P ≤ H)
    (hk : P*(H+P^2) ≤ K) (hb : (P:ℝ)^3 ≤ B)
    (h : P ≤ f.d*f.e ∧ f.d ≤ P ∧ f.e ≤ P) :
    Farey.task H K J (fun f => f.allocation B) (fun f => J/(f.d*f.e))
      (wired (wire P B) (aux F (H-4*P) (K+2*P))) f := by
  obtain ⟨hlo,hd,he⟩ := h
  have hhi : f.d*f.e ≤ P^2 := by rw [pow_two]; exact Nat.mul_le_mul hd he
  have hfit := f.fits_exact (G:=H-(f.d+f.e)) (K:=K) (J:=K+2*P) (H:=H-4*P)
    (by omega) (by omega)
  intro S _ g hc
  have hk' := (Nat.mul_le_mul_left P (Nat.add_le_add_left hhi H)).trans hk
  have hb' : (P:ℝ)*(f.d*f.e:ℝ) ≤ B := by
    apply le_trans _ hb
    rw [pow_succ',← Nat.cast_mul]
    exact_mod_cast Nat.mul_le_mul_left P hhi
  exact f.leaf F hp hlo hk' hb' (by omega) f.hd f.he hfit g hc J

theorem kept (J : ℕ) : (J:ℝ) * Farey.mass f ≤ ((J/(f.d*f.e):ℕ):ℝ) + 1 := by
  rw [Farey.mass,mul_one_div,← Nat.cast_mul]
  have hpos := f.pos_area
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Nat.lt_div_mul_add (a:=J) hpos).le.trans
    (show J/(f.d*f.e)*(f.d*f.e)+f.d*f.e ≤ (J/(f.d*f.e)+1)*(f.d*f.e) by
      rw [Nat.add_mul,Nat.one_mul])

end Wedge

namespace Farey

def take (t : Farey) (J : ℕ) := t.add (fun f => J/(f.d*f.e))

theorem take_lower (t : Farey) (J : ℕ) :
    (J:ℝ) * t.total mass ≤ (t.take J:ℝ)+(t.count:ℝ) :=
  yield (All.full t (fun f => f.kept J))

theorem release_part (F : Type u) [Field F] [Infinite F] {t : Farey} (valid : t.Valid)
    (h : t.All (fun f => P ≤ f.d*f.e ∧ f.d ≤ P ∧ f.e ≤ P))
    (hp : 10 ≤ P) (hH : 10*P ≤ H)
    (hk : P*(H+P^2) ≤ K) (hb : (P:ℝ)^3 ≤ B)
    (cap : B*t.total mass ≤ V)
    {S : Type} [Fintype S] (g : S → Band H 0) (hc : t.All (covers g)) (J : ℕ) :
    Deg (copies J (wired V (sector F K g)))
      (copies (t.take J) (wired (wire P B) (aux F (H-4*P) (K+2*P)))) := by
  have pos : 0 ≤ B := (by positivity : 0 ≤ (P:ℝ)^3).trans hb
  have fit := (budget (v:=fun f => f.allocation B)
    (All.full t (fun f => f.allocation_le pos))).trans cap
  apply (independently J (wire_le _ (Nat.cast_le (α:=ℝ) |>.mp fit))).trans
  exact batch valid (h.imp (fun f => f.standard F J hp hH hk hb)) g hc

end Farey
end BorderRank.Steering
