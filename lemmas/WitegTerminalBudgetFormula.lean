import WitegTerminalMass
import WitegBudgetSmall
import WitegTerminalLeaf

/-! Identification of the kernel-checked configuration arithmetic with the
Mathlib finite geometric bounds for terminal donor mass. -/
namespace WitegTerminalBudgetFormula
open WitegForest

abbrev kMax := ConfigBudget.kLimit
abbrev iMax := ConfigBudget.iLimit

/-- The stock rational recurrence and the Mathlib recurrence take the same steps. -/
theorem geom_eq (r : ℚ) (n : ℕ) : BudgetGeometric.geom r n = WitegSmoothTail.geom r n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x : ℚ => x+r^n) ih

theorem budget_eq (K I : ℕ) (r s : ℚ) :
    BudgetGeometric.budget K I r s = WitegTerminalMass.budget K I r s := by
  simp only [BudgetGeometric.budget, WitegTerminalMass.budget,geom_eq]

/-- The exact finite reciprocal sum, written with Mathlib finite-sum notation. -/
theorem reciprocal_sum (w n : ℕ) :
    Fraction.reciprocalSum ((List.range n).map (w^·)) = ∑ i ∈ Finset.range n, 1/(w:ℚ)^i := by
  rw [BudgetGeometric.finite_powers, geom_eq]
  induction n with
  | zero => simp [WitegSmoothTail.geom]
  | succ n ih =>
    rw [WitegSmoothTail.geom,Finset.sum_range_succ,ih,div_pow,one_pow]

/-- The three explicit rational terms agree for arbitrary rectangle bounds. -/
theorem explicit_budget {w Z : ℕ} (hw : 1<w) (hZ : 1<Z) (K I : ℕ) :
    BudgetGeometric.explicitBudget w Z K I = WitegTerminalMass.budget K I (1/(w:ℚ)) (1/(Z:ℚ)) :=
  (BudgetGeometric.explicit_eq hw hZ K I).trans (budget_eq K I _ _)

/-- The cutoffs here are exactly those used by the search's makeConfig. -/
theorem budgetValue_eq {w Z : ℕ} (hw : 1<w) (hZ : 1<Z) :
    ConfigBudget.budgetValue w Z = WitegTerminalMass.budget (kMax Z) (iMax w Z) (1/(w:ℚ)) (1/(Z:ℚ)) :=
  (BudgetGeometric.budgetValue_eq hw hZ).trans (budget_eq _ _ _ _)

theorem tailCap_eq_budget (w e : ℕ) (mode : WitegForest.Mode)
    (ok : (WitegForest.makeConfig w e mode).valid = true) :
    let Z := 2^e
    Fraction.value (WitegForest.makeConfig w e mode).tailCap =
      (1 - (WitegTerminalMass.budget (kMax Z) (iMax w Z) (1/(w:ℚ)) (1/(Z:ℚ)) -
        BudgetGeometric.correctionValue Z mode))⁻¹ := by
  exact (BudgetGeometric.tailCap_eq w e mode ok).trans (by rw [budget_eq])

/-- The valid configuration supplies the strict smallness bound for omitted_product. -/
theorem corrected_lt_one (w e : ℕ) (mode : Mode) (ok : (makeConfig w e mode).valid = true) :
    let Z := 2^e
    WitegTerminalMass.budget (kMax Z) (iMax w Z) (1/(w:ℚ)) (1/(Z:ℚ)) -
      BudgetGeometric.correctionValue Z mode < 1 := by
  have h := BudgetGeometric.corrected_lt_one w e mode ok
  simpa only [budget_eq] using h

/-- With the actual remaining terminal primes as a finite set, a bound for the
unlisted mass supplies exactly the stored upper multiplier at this leaf. -/
theorem terminal_product (w e : ℕ) (mode : Mode) (ok : (makeConfig w e mode).valid = true)
    (actual : Finset ℕ) (possible : List ℕ) (actual_valid : ∀ p∈actual, 1<p)
    (possible_valid : ∀ p∈possible, 1<p)
    (mass : ∑ p ∈ actual \ possible.toFinset, WitegTerminalCap.cost p ≤
      WitegTerminalMass.budget (kMax (2^e)) (iMax w (2^e)) (1/(w:ℚ)) (1/((2^e:ℕ):ℚ)) -
        BudgetGeometric.correctionValue (2^e) mode) :
    (∏ p ∈ actual, WitegTerminalCap.cap p) ≤
      WitegTerminalCap.caps possible * Fraction.value (makeConfig w e mode).tailCap := by
  rw [tailCap_eq_budget w e mode ok]
  simpa only [one_div] using WitegTerminalLeaf.bound actual_valid possible_valid mass (corrected_lt_one w e mode ok)

/-- Unrefined rows charge every hidden donor to one of the three geometric strips. -/
theorem ordinary_product {w z e : ℕ} (ok : (makeConfig w e .ordinary).valid = true)
    (order : 2<w) (wz : w<z) (floor : 2^e≤z) (actual : Finset ℕ) (possible : List ℕ)
    (actual_valid : ∀ p∈actual, 1<p) (possible_valid : ∀ p∈possible, 1<p)
    (support : ∀ p∈actual \ possible.toFinset, WitegTerminalCoverage.terminal w z p)
    (even : ∀ p∈actual \ possible.toFinset, 2 ∣ p+1)
    (hidden : ∀ p∈actual \ possible.toFinset, WitegTerminalCoverage.omitted (kMax (2^e))
      (iMax w (2^e)) (WitegTerminalCoverage.exponents w z p)) :
    (∏ p ∈ actual, WitegTerminalCap.cap p) ≤ WitegTerminalCap.caps possible *
      Fraction.value (makeConfig w e .ordinary).tailCap := by
  apply terminal_product w e .ordinary ok actual possible actual_valid possible_valid
  have hZ := ((ConfigBudget.valid_iff w e .ordinary).mp ok).2.1
  simpa only [BudgetGeometric.correctionValue,sub_zero] using
    WitegTerminalMass.omitted_mass_le order wz hZ floor _ support even hidden

/-- For the residue rows, six prohibited triples yield the stored corrected multiplier. -/
theorem six_hole_product {w z e : ℕ} (ok : (makeConfig w e .sixHoles).valid = true)
    (order : 2<w) (wz : w<z) (floor : 2^e≤z) (residue : z%3=2)
    (actual : Finset ℕ) (possible : List ℕ) (actual_valid : ∀ p∈actual, 1<p)
    (possible_valid : ∀ p∈possible, 1<p)
    (support : ∀ p∈actual \ possible.toFinset, WitegTerminalCoverage.terminal w z p)
    (even : ∀ p∈actual \ possible.toFinset, 2 ∣ p+1)
    (hidden : ∀ p∈actual \ possible.toFinset, WitegTerminalCoverage.omitted (kMax (2^e))
      (iMax w (2^e)) (WitegTerminalCoverage.exponents w z p))
    (prime : ∀ p∈actual \ possible.toFinset, p.Prime) (large : ∀ p∈actual \ possible.toFinset, 3<p) :
    (∏ p ∈ actual, WitegTerminalCap.cap p) ≤ WitegTerminalCap.caps possible *
      Fraction.value (makeConfig w e .sixHoles).tailCap := by
  apply terminal_product w e .sixHoles ok actual possible actual_valid possible_valid
  have hZ := ((ConfigBudget.valid_iff w e .sixHoles).mp ok).2.1
  exact WitegTerminalMass.omitted_mass_six_holes order wz hZ floor residue _ support even hidden prime large

#print axioms corrected_lt_one
#print axioms terminal_product
#print axioms ordinary_product
#print axioms six_hole_product
#print axioms geom_eq
#print axioms budget_eq
#print axioms reciprocal_sum
#print axioms explicit_budget
#print axioms budgetValue_eq
#print axioms tailCap_eq_budget
end WitegTerminalBudgetFormula
