prelude
import WitegBudgetGeometric
import Init.Omega

namespace WitegForest.BudgetGeometric
open Fraction ConfigBudget

/-- Validity of the real search configuration supplies the strict mass guard
needed by the geometric upper-product lemma. -/
theorem corrected_lt_one (w e : Nat) (mode : Mode) (ok : (makeConfig w e mode).valid = true) :
    let Z := 2^e
    budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) - correctionValue Z mode < 1 := by
  let Z := 2^e
  let t := (raw w Z).sub (correction Z mode)
  let D := budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) - correctionValue Z mode
  change D<1
  have valid := (valid_iff w e mode).mp ok
  have small : t.lt one = true := valid.2.2.2.2
  have order : t.num < t.den := by simpa [Fraction.lt,one] using small
  have num : 0 < (makeConfig w e mode).tailCap.num := by change 0<t.den; omega
  have den := (corrected_budget w e mode ok).1
  have cap_pos : 0 < value (makeConfig w e mode).tailCap := by
    rw [value_eq_div,Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_pos.mpr num) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr den))
  have eq : value (makeConfig w e mode).tailCap = (1-D)⁻¹ := tailCap_eq w e mode ok
  have diff : 0<1-D := Rat.inv_pos.mp (eq ▸ cap_pos)
  have enlarged : 0+D < (1-D)+D := Rat.add_lt_add_right.mpr diff
  simpa only [Rat.zero_add,Rat.sub_add_cancel] using enlarged

#print axioms corrected_lt_one
end WitegForest.BudgetGeometric
