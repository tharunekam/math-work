prelude
import Arc122Arithmetic
import Init.Data.List.Range
import Init.Data.List.Lemmas
import Init.Omega

namespace Erdos39.PrefixCyclicSimple

open Arc122Arithmetic

def simpleSupply (i : Nat) : Nat :=
  let m := cyclicPrime*(cyclicPrime-1)
  let length := min m (min (diameter+1) (2^scaleAt i))
  (length*(cyclicFree i-forbidden) + m - 1)/m

/-- Deleting one endpoint per forbidden edge gives all thirty quotas, without
any degree, permutation, or independence-number estimate. -/
theorem simple_rows (i : Nat) (hi : i<30) :
    quota (scaleAt i)+1117 ≤ simpleSupply i := by
  have hall : (List.range' 0 30).all
      (fun k => decide (quota (scaleAt k)+1117 ≤ simpleSupply k)) = true := by decide
  have hin : i∈List.range' 0 30 := List.mem_range'.mpr ⟨i,hi,by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp hall i hin)

theorem binding_row :
    scaleAt 15=42 ∧ cyclicFree 15=1312192 ∧ quota (scaleAt 15)=1084 ∧
    simpleSupply 15=2201 := by decide

end Erdos39.PrefixCyclicSimple
