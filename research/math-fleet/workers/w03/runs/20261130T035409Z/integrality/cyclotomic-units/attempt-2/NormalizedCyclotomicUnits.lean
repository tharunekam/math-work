import Mathlib

/-!
# Normalized cyclotomic polynomials as a Möbius product of power-series units

Project: tharunekam/open-math-agents only.

This is the exact, untruncated identity needed by the all-index integrality
coefficient bridge. It normalizes the first cyclotomic polynomial to `1 - X`,
constructs actual units over `PowerSeries ℤ`, and applies Mathlib's existing
multiplicative Möbius inversion. It makes no coefficient-grid parity,
nonnegativity, full-target, or native-verification claim.

At authoring this source is a candidate pending the pinned Lean/Mathlib run.
-/

open scoped BigOperators

noncomputable section

namespace A086811Review

/-- Constant-one normalization; the only changed index is one. -/
def normalizedCyclotomic (d : ℕ) : Polynomial ℤ :=
  if d = 1 then 1 - Polynomial.X else Polynomial.cyclotomic d ℤ

@[simp]
theorem normalizedCyclotomic_coeff_zero (d : ℕ) :
    (normalizedCyclotomic d).coeff 0 = 1 := by
  by_cases hd1 : d = 1
  · simp [normalizedCyclotomic, hd1]
  by_cases hd0 : d = 0
  · simp [normalizedCyclotomic, hd0]
  have hd : 1 < d := by omega
  simpa only [normalizedCyclotomic, if_neg hd1] using
    Polynomial.cyclotomic_coeff_zero ℤ hd

/-- A power series with constant coefficient one, packaged as an actual unit.
The inverse is Mathlib's integral `invOfUnit`, so no coefficient-field change
or choice of a fraction-field embedding is needed. -/
def unitOfConstantOne (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f = 1) : (PowerSeries ℤ)ˣ where
  val := f
  inv := f.invOfUnit 1
  val_inv := PowerSeries.mul_invOfUnit f 1 (by simpa using hf)
  inv_val := PowerSeries.invOfUnit_mul f 1 (by simpa using hf)

@[simp]
theorem unitOfConstantOne_coe (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f = 1) :
    (unitOfConstantOne f hf : PowerSeries ℤ) = f := rfl

/-- The constant-one cyclotomic normalization as a unit. -/
def normalizedCyclotomicUnit (d : ℕ) : (PowerSeries ℤ)ˣ :=
  unitOfConstantOne (normalizedCyclotomic d : PowerSeries ℤ)
    (by simpa using normalizedCyclotomic_coeff_zero d)

@[simp]
theorem normalizedCyclotomicUnit_coe (d : ℕ) :
    (normalizedCyclotomicUnit d : PowerSeries ℤ) =
      (normalizedCyclotomic d : PowerSeries ℤ) := rfl

/-- The index-zero value is one only to make the unit-valued sequence total.
Every divisor used by the theorems below is positive. -/
def oneSubPowPolynomial (e : ℕ) : Polynomial ℤ :=
  if e = 0 then 1 else 1 - Polynomial.X ^ e

@[simp]
theorem oneSubPowPolynomial_coeff_zero (e : ℕ) :
    (oneSubPowPolynomial e).coeff 0 = 1 := by
  by_cases he : e = 0
  · simp [oneSubPowPolynomial, he]
  · simp [oneSubPowPolynomial, he, Ne.symm he]

/-- The unit with value `1 - X^e` at positive indices. -/
def oneSubPowUnit (e : ℕ) : (PowerSeries ℤ)ˣ :=
  unitOfConstantOne (oneSubPowPolynomial e : PowerSeries ℤ)
    (by simpa using oneSubPowPolynomial_coeff_zero e)

@[simp]
theorem oneSubPowUnit_coe_of_pos {e : ℕ} (he : 0 < e) :
    (oneSubPowUnit e : PowerSeries ℤ) = 1 - PowerSeries.X ^ e := by
  simp [oneSubPowUnit, oneSubPowPolynomial, Nat.ne_of_gt he]

/-- The normalized cyclotomic divisor product is `1 - X^d`, including `d=1`.
The sign correction is made exactly once, at the divisor one. -/
theorem normalizedCyclotomic_prod (d : ℕ) (hd : 0 < d) :
    (∏ e ∈ d.divisors, normalizedCyclotomic e) =
      1 - Polynomial.X ^ d := by
  classical
  have hmem : 1 ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd d, Nat.ne_of_gt hd⟩
  let R : Polynomial ℤ := ∏ e ∈ d.divisors.erase 1, Polynomial.cyclotomic e ℤ
  have hrest :
      (∏ e ∈ d.divisors.erase 1, normalizedCyclotomic e) = R := by
    apply Finset.prod_congr rfl
    intro e he
    have he1 : e ≠ 1 := (Finset.mem_erase.mp he).1
    simp only [normalizedCyclotomic, if_neg he1]
  have hnorm :
      (∏ e ∈ d.divisors, normalizedCyclotomic e) =
        (1 - Polynomial.X) * R := by
    calc
      (∏ e ∈ d.divisors, normalizedCyclotomic e) =
          normalizedCyclotomic 1 *
            (∏ e ∈ d.divisors.erase 1, normalizedCyclotomic e) :=
        (Finset.mul_prod_erase d.divisors normalizedCyclotomic hmem).symm
      _ = (1 - Polynomial.X) * R := by
        rw [hrest]
        simp [normalizedCyclotomic]
  have hcycl :
      ((Polynomial.X : Polynomial ℤ) - 1) * R =
        (Polynomial.X : Polynomial ℤ) ^ d - 1 := by
    have hsplit := Finset.mul_prod_erase d.divisors
      (fun e : ℕ => Polynomial.cyclotomic e ℤ) hmem
    rw [Polynomial.cyclotomic_one] at hsplit
    exact hsplit.trans (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
  calc
    (∏ e ∈ d.divisors, normalizedCyclotomic e) =
        (1 - Polynomial.X) * R := hnorm
    _ = -((Polynomial.X - 1) * R) := by rw [← neg_mul, neg_sub]
    _ = -(Polynomial.X ^ d - 1) := congrArg Neg.neg hcycl
    _ = 1 - Polynomial.X ^ d := neg_sub _ _

private theorem normalizedCyclotomicUnit_prod_coe (s : Finset ℕ) :
    (((∏ e ∈ s, normalizedCyclotomicUnit e) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (((∏ e ∈ s, normalizedCyclotomic e) : Polynomial ℤ) : PowerSeries ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
      simp only [Finset.prod_insert he, Units.val_mul,
        normalizedCyclotomicUnit_coe, Polynomial.coe_mul, ih]

/-- The divisor product identity in the commutative group of actual units. -/
theorem normalizedCyclotomicUnit_prod (d : ℕ) (hd : 0 < d) :
    (∏ e ∈ d.divisors, normalizedCyclotomicUnit e) = oneSubPowUnit d := by
  apply Units.ext
  rw [normalizedCyclotomicUnit_prod_coe, normalizedCyclotomic_prod d hd,
    oneSubPowUnit_coe_of_pos hd]
  simp

/-- Exact Möbius inversion, with exponents in `ℤ` and products in the unit
group. This is the untruncated cyclotomic identity needed by the coefficient
bridge; no reciprocal identity is postulated as a hypothesis. -/
theorem normalizedCyclotomicUnit_eq_moebius_product (d : ℕ) (hd : 0 < d) :
    normalizedCyclotomicUnit d =
      ∏ e ∈ d.divisors,
        oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e) := by
  have hinversion :=
    (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq
      (f := normalizedCyclotomicUnit) (g := oneSubPowUnit)).mp
      (fun n hn => normalizedCyclotomicUnit_prod n hn)
  have h := hinversion d hd
  rw [Nat.prod_divisorsAntidiagonal'
    (fun a b => oneSubPowUnit b ^ ArithmeticFunction.moebius a)] at h
  exact h.symm

/-- The same identity in the ambient integral formal-power-series ring. -/
theorem normalizedCyclotomic_series_eq_moebius_product (d : ℕ) (hd : 0 < d) :
    (normalizedCyclotomic d : PowerSeries ℤ) =
      ∏ e ∈ d.divisors,
        (((oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e)) :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  have h := congrArg (fun u : (PowerSeries ℤ)ˣ => (u : PowerSeries ℤ))
    (normalizedCyclotomicUnit_eq_moebius_product d hd)
  simpa using h

/-- The exceptional sign of the first cyclotomic polynomial has no effect
on coefficients in degree at least two. The index-zero case also causes no
issue here, although the Möbius product itself is only used at positive d. -/
theorem normalizedCyclotomic_coeff_eq (d n : ℕ) (hn : 2 ≤ n) :
    (normalizedCyclotomic d).coeff n =
      (Polynomial.cyclotomic d ℤ).coeff n := by
  by_cases hd : d = 1
  · subst d
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    simp [normalizedCyclotomic, Polynomial.cyclotomic_one,
      Polynomial.coeff_one, Polynomial.coeff_X, hn0, hn1,
      Ne.symm hn0, Ne.symm hn1]
  · simp only [normalizedCyclotomic, if_neg hd]

/-- Degree-at-least-two coefficient interface for the unit representation. -/
theorem normalizedCyclotomicUnit_coeff_eq (d n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff n (normalizedCyclotomicUnit d : PowerSeries ℤ) =
      (Polynomial.cyclotomic d ℤ).coeff n := by
  simpa using normalizedCyclotomic_coeff_eq d n hn

end A086811Review

end
