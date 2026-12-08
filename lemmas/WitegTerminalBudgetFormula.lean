import WitegTerminalMass
import WitegConfigBudget

/-! The exact rational formula and integer cutoffs used for terminal pricing. -/
namespace WitegTerminalBudgetFormula

def kMax (Z : ℕ) : ℕ := max 100 (Z.log2+13)
def iMax (w Z : ℕ) : ℕ := max 5 ((Z.log2+13)/w.log2)

def invSum (w : ℕ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, 1/(w:ℚ)^i

theorem invSum_eq_geom (w n : ℕ) :
    invSum w n = WitegSmoothTail.geom (1/(w:ℚ)) n := by
  induction n with
  | zero => simp [invSum,WitegSmoothTail.geom]
  | succ n ih =>
    change (∑ i ∈ Finset.range (n+1), 1/(w:ℚ)^i) = _
    rw [Finset.sum_range_succ, WitegSmoothTail.geom]
    change invSum w n + 1/(w:ℚ)^n = _
    rw [ih, div_pow, one_pow]

/-- These are the three terms computed by `even_abundance.py`. -/
def raw (w Z K I : ℕ) : ℚ :=
  2*(w:ℚ)/(((w:ℚ)-1)*((Z:ℚ)-1)) +
    2*((w:ℚ)/((w:ℚ)-1)-invSum w (I+1)) + (2/(2:ℚ)^K)*invSum w (I+1)

private theorem reciprocal_geom {x : ℚ} (hx : 1 < x) :
    1/(1-1/x) = x/(x-1) ∧ (1/x)/(1-1/x) = 1/(x-1) := by
  have xp : 0<x := lt_trans zero_lt_one hx
  have xm : 0<x-1 := sub_pos.mpr hx
  have gap : 0<1-1/x := sub_pos.mpr ((div_lt_one xp).mpr hx)
  constructor <;> field_simp [ne_of_gt xp, ne_of_gt xm, ne_of_gt gap] <;> ring

theorem raw_eq_budget {w Z : ℕ} (hw : 1<w) (hZ : 1<Z) (K I : ℕ) :
    raw w Z K I = WitegTerminalMass.budget K I (1/(w:ℚ)) (1/(Z:ℚ)) := by
  have wq : (1:ℚ)<w := by exact_mod_cast hw
  have Zq : (1:ℚ)<Z := by exact_mod_cast hZ
  rw [raw, WitegTerminalMass.budget, (reciprocal_geom wq).1,
    (reciprocal_geom Zq).2, invSum_eq_geom, div_pow, one_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact six-hole correction used for the residue rows. -/
theorem corrected_eq_budget {w Z : ℕ} (hw : 1<w) (hZ : 1<Z) (r : Bool) :
    raw w Z (kMax Z) (iMax w Z) - (if r then 1365/(1024*(Z:ℚ)) else 0) =
    WitegTerminalMass.budget (kMax Z) (iMax w Z) (1/(w:ℚ)) (1/(Z:ℚ)) -
      (if r then (1365/1024:ℚ)*(1/(Z:ℚ)) else 0) := by
  rw [raw_eq_budget hw hZ]
  cases r <;> simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

private theorem reciprocal_list (xs : List ℕ) :
    WitegForest.Fraction.reciprocalSum xs = (xs.map (fun n => 1/(n:ℚ))).sum := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp [WitegForest.Fraction.reciprocalSum,WitegForest.Fraction.value_eq_div,ih]

private theorem range_sum (w n : ℕ) :
    ((List.range n).map (fun i => 1/(w:ℚ)^i)).sum = invSum w n := by
  induction n with
  | zero => simp [invSum]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [invSum,Finset.sum_range_succ]

private theorem reciprocal_powers (w Z : ℕ) :
    WitegForest.Fraction.reciprocalSum (WitegForest.ConfigBudget.powers w Z) =
      invSum w (iMax w Z+1) := by
  rw [reciprocal_list]
  simpa only [WitegForest.ConfigBudget.powers,WitegForest.ConfigBudget.iLimit,iMax,
    List.map_map, Function.comp_def, Nat.cast_pow] using range_sum w (iMax w Z+1)

/-- The stock rational value in the real configuration equals the geometric mass budget. -/
theorem budgetValue_eq {w Z : ℕ} (hw : 1<w) (hZ : 1<Z) :
    WitegForest.ConfigBudget.budgetValue w Z =
      WitegTerminalMass.budget (kMax Z) (iMax w Z) (1/(w:ℚ)) (1/(Z:ℚ)) := by
  rw [← raw_eq_budget hw hZ]
  simp [WitegForest.ConfigBudget.budgetValue,WitegForest.ConfigBudget.infinite,
    WitegForest.Fraction.value_eq_div,reciprocal_powers,raw,kMax,WitegForest.ConfigBudget.kLimit,
    Nat.cast_sub (Nat.le_of_lt hw), Nat.cast_sub (Nat.le_of_lt hZ)]

def geometricCorrection (Z : ℕ) : WitegForest.Mode → ℚ
  | .ordinary => 0
  | .parity => 4/(3*(Z:ℚ))
  | .sixHoles => (1365/1024:ℚ)*(1/(Z:ℚ))

theorem correction_eq (Z : ℕ) (mode : WitegForest.Mode) :
    WitegForest.Fraction.value (WitegForest.ConfigBudget.correction Z mode) = geometricCorrection Z mode := by
  cases mode <;> simp [WitegForest.ConfigBudget.correction,WitegForest.Fraction.value_eq_div,
    geometricCorrection,div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]

theorem tailCap_eq_budget (w e : ℕ) (mode : WitegForest.Mode)
    (ok : (WitegForest.makeConfig w e mode).valid = true) :
    let Z := 2^e
    WitegForest.Fraction.value (WitegForest.makeConfig w e mode).tailCap =
      (1 - (WitegTerminalMass.budget (kMax Z) (iMax w Z) (1/(w:ℚ)) (1/(Z:ℚ)) -
        geometricCorrection Z mode))⁻¹ := by
  obtain ⟨hw,hZ,_⟩ := (WitegForest.ConfigBudget.valid_iff w e mode).mp ok
  exact (WitegForest.ConfigBudget.corrected_budget w e mode ok).2.trans (by
    rw [budgetValue_eq hw hZ,correction_eq])

#print axioms reciprocal_list
#print axioms range_sum
#print axioms reciprocal_powers
#print axioms budgetValue_eq
#print axioms correction_eq
#print axioms tailCap_eq_budget
#print axioms invSum_eq_geom
#print axioms reciprocal_geom
#print axioms raw_eq_budget
#print axioms corrected_eq_budget
end WitegTerminalBudgetFormula
