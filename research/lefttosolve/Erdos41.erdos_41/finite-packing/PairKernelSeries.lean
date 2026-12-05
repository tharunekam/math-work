module
prelude
public import Init

@[expose] public section
namespace Erdos41.PairKernelSeries

/-- T and its partial series use the same strictly positive denominator.
Start with T₀=1 and T_(j+1)/T_j=(2j+1)²/((4j+3)(4j+5)). -/
structure State where
  term : Nat
  total : Nat
  denom : Nat

def state : Nat → State
  | 0 => ⟨1,1,1⟩
  | j+1 =>
    let s := state j
    let a := (2*j+1)^2
    let b := (4*j+3)*(4*j+5)
    ⟨s.term*a,s.total*b+s.term*a,s.denom*b⟩

theorem positive_denominator (j : Nat) : 0 < (state j).denom := by
  induction j with
  | zero => decide
  | succ j ih =>
    change 0 < (state j).denom * ((4*j+3)*(4*j+5))
    exact Nat.mul_pos ih (Nat.mul_pos (by omega) (by omega))

/-- The partial sum alone yields C₁ > 1.55018657930360183984. -/
theorem lower_twenty_decimals :
    155018657930360183984 * 3 * (state 40).denom^2 <
      100000000000000000000 * 4 * (state 40).total^2 := by decide +kernel

end Erdos41.PairKernelSeries
#print axioms Erdos41.PairKernelSeries.positive_denominator
#print axioms Erdos41.PairKernelSeries.lower_twenty_decimals
