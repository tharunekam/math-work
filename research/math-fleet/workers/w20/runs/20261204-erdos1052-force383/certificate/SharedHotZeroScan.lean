import Mathlib

/- Append after the checked hot-table, short pure cap, additive hybrid and
full direct hot leaf. The second opcode selects a disjunction; it evaluates
the full leaf only after the hybrid leaf fails. -/
namespace FleetCertificate.SharedPrice
open W20ShortFactorDispatch

def hotZeroScanPureLeaf (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let U := (s.tokens.map (zeroScanIncrement hotTable s.lower m)).sum
  let P := ShortPureTable.concretePureTable s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

theorem hotZeroScanPureLeaf_sound (small : smallPureCheck isComposite = true)
    (s : State) (accepted : hotZeroScanPureLeaf s = true) : ¬ Counterexample s := by
  apply zeroScanLeaf_sound isComposite (@W20ShortFactorDispatch.isComposite_sound)
    small hotTable hotTable_valid s
  simpa only [hotZeroScanPureLeaf, zeroScanLeaf,
    ShortPureTable.roundedPure_eq_concretePureTable] using accepted

def hotAdaptivePureLeaf (s : State) : Bool := hotHybridPureLeaf s || hotPureLeaf s

theorem hotAdaptivePureLeaf_sound (small : smallPureCheck isComposite = true)
    (s : State) (accepted : hotAdaptivePureLeaf s = true) : ¬ Counterexample s := by
  have either : hotHybridPureLeaf s = true ∨ hotPureLeaf s = true := by
    simpa only [hotAdaptivePureLeaf, Bool.or_eq_true] using accepted
  exact either.elim (hotHybridPureLeaf_sound small s) (hotPureLeaf_sound small s)

end FleetCertificate.SharedPrice
