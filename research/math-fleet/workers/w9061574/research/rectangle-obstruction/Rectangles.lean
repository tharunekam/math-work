import Mathlib

namespace Erdos203Rectangles

/-- A periodic power congruence forces the actual multiplicative order
to divide its advertised rectangular period. -/
theorem order_dvd_period {g p r a : ℕ} [Fact p.Prime] (hu : (g : ZMod p) ≠ 0)
    (h : ∀ k : ℕ, k ≡ r [MOD a] → g ^ k ≡ g ^ r [MOD p]) :
    orderOf (g : ZMod p) ∣ a := by
  have hr : r + a ≡ r [MOD a] := by simp [Nat.ModEq]
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h (r + a) hr)
  push_cast at he
  rw [pow_add] at he
  apply orderOf_dvd_of_pow_eq_one
  exact mul_left_cancel₀ (pow_ne_zero _ hu) (by simpa using he)

/-- Fraction of pairs outside the simultaneous divisibility event. -/
private def weight (p : ℕ) : ℚ := 1 - 1 / (p : ℚ)^2

private lemma weight_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ weight p := by
  have h : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℚ) < (p : ℚ)^2 := by positivity
  unfold weight
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hpos).mpr
  nlinarith [sq_nonneg ((p : ℚ)-1)]

private lemma weight_le_one (p : ℕ) : weight p ≤ 1 := by
  unfold weight
  have hp : (0 : ℚ) ≤ 1 / (p : ℚ)^2 := by positivity
  linarith

private def localFactor (D p : ℕ) : ℚ :=
  if p.Prime ∧ p ∣ D then weight p else 1

private lemma weight_le_local (D p : ℕ) : weight p ≤ localFactor D p := by
  unfold localFactor
  split_ifs <;> first | exact le_rfl | exact weight_le_one p

private def initial : ℚ := ∏ i ∈ Finset.range 10,
  if (2*i+3).Prime then weight (2*i+3) else 1

private def mass (D n : ℕ) : ℚ :=
  ∏ i ∈ Finset.range n, localFactor D (2*i+3)

private lemma mass_nonneg (D n : ℕ) : 0 ≤ mass D n := by
  apply Finset.prod_nonneg
  intro i _
  exact le_trans (weight_nonneg (by omega)) (weight_le_local D (2*i+3))

private lemma initial_le_mass (D : ℕ) : initial ≤ mass D 10 := by
  apply Finset.prod_le_prod
  · intro i _
    split_ifs
    · apply weight_nonneg; omega
    · norm_num
  · intro i _
    by_cases h : (2*i+3).Prime
    · simpa [h] using weight_le_local D (2*i+3)
    · simp [localFactor, h]

private def curve (x : ℚ) : ℚ := (43*x+484)/(44*(x+11))

private lemma curve_step {x : ℚ} (hx : 0 ≤ x) :
    curve (x+1) ≤ curve x * (1 - 1/(2*x+23)^2) := by
  have h1 : x+11 ≠ 0 := by linarith
  have h2 : 2*x+23 ≠ 0 := by linarith
  have eqn : curve x * (1 - 1/(2*x+23)^2) =
      ((43*x+484)*(x+12))/(11*(2*x+23)^2) := by
    unfold curve
    field_simp [h1,h2]; ring
  rw [eqn]
  unfold curve
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

private theorem prefix_lower (D n : ℕ) :
    initial * curve n ≤ mass D (10+n) := by
  have hinit : 0 ≤ initial := by decide +kernel
  induction n with
  | zero =>
    have h0 : curve 0 = 1 := by norm_num [curve]
    simpa [h0] using initial_le_mass D
  | succ n ih =>
    have step := curve_step (x:=(n:ℚ)) (Nat.cast_nonneg n)
    have cast_eq : ((2*(10+n)+3 : ℕ) : ℚ) = 2*(n:ℚ)+23 := by push_cast; ring
    have equiv : weight (2*(10+n)+3) = 1 - 1/(2*(n:ℚ)+23)^2 := by rw [weight, cast_eq]
    have small : 0 ≤ 1 - 1/(2*(n:ℚ)+23)^2 := by
      rw [← equiv]
      apply weight_nonneg; omega
    have hfac : 1 - 1/(2*(n:ℚ)+23)^2 ≤ localFactor D (2*(10+n)+3) := by
      rw [← equiv]; exact weight_le_local _ _
    rw [show 10+n.succ = (10+n)+1 by omega]
    change initial * curve (n.succ : ℚ) ≤ ∏ i ∈ Finset.range ((10+n)+1), localFactor D (2*i+3)
    rw [Finset.prod_range_succ, Nat.cast_succ]
    calc
      _ ≤ initial * (curve n * (1 - 1/(2*(n:ℚ)+23)^2)) := mul_le_mul_of_nonneg_left step hinit
      _ = (initial * curve n) * (1 - 1/(2*(n:ℚ)+23)^2) := by ring
      _ ≤ _ := mul_le_mul ih hfac small (mass_nonneg D (10+n))

/-- For any choice of power D, over a complete common period the local
survival factors from its odd prime divisors and the Sophie-Germain exclusion
leave strictly more than three quarters of the exponent pairs. -/
theorem hybrid_survival (D n : ℕ) :
    (3/4 : ℚ) < (15/16 : ℚ) * ∏ i ∈ Finset.range (10+n),
      (if (2*i+3).Prime ∧ (2*i+3) ∣ D then 1 - 1 / ((2*i+3:ℕ):ℚ)^2 else 1) := by
  change (3/4:ℚ) < 15/16 * mass D (10+n)
  have hinit : 0 ≤ initial := by decide +kernel
  have hconstant : (3/4:ℚ) < 15/16 * (initial * (43/44)) := by decide +kernel
  have hc : (43/44 : ℚ) ≤ curve n := by
    unfold curve
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  calc
    _ < 15/16 * (initial * (43/44)) := hconstant
    _ ≤ 15/16 * (initial * curve n) := by gcongr
    _ ≤ 15/16 * mass D (10+n) := by gcongr; exact prefix_lower D n

end Erdos203Rectangles
