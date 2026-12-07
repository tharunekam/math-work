module
prelude
public import RamseyPivotReserve
public import RamseyAlterationFinite
public import Init.Data.Fin.Iterate

@[expose] public section

namespace Erdos77PivotReserve

open Erdos77RamseyEntropy

/-- Rational upper budget with 11/4 above exp(1). -/
def test (k n : Nat) : Bool := decide
  (11*(2*(binomialViaFalling k 2*binomialViaFalling n (k-2)+1))≤4*2^(binomialViaFalling k 2))

theorem rank_window_cases : ∀ i : Fin 15,
    let k := 216+2*i.val
    test k (pivot k (k/2-1)+1)=true := by decide +kernel

theorem edit_window_cases : ∀ i : Fin 8,
    let k := 230+2*i.val
    test k (reserve k (k/2-1)+1)=true := by decide +kernel

end Erdos77PivotReserve

#print axioms Erdos77PivotReserve.rank_window_cases
#print axioms Erdos77PivotReserve.edit_window_cases
