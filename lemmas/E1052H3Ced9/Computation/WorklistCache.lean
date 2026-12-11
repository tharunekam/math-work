import Worklist
import BaseThreeCache

/-! The checked power cache changes only the evaluator, not the search semantics. -/
namespace E1052H3Ced9.WorklistCache
open WitegForest E1052H3Ced9.Computation

def test (cache : Cache) (mode : Mode) (w cell : Nat) : Bool :=
  let code := WitegNumericInstructions.expand (cell >>> 7)
  Worklist.run (filter cache) w 53 mode (2^(cell%128)) code (code.log2+2)

theorem single (cache : Cache) (checked : Computation.checked cache=true)
    (mode : Mode) (w cell : Nat) (h : test cache mode w cell = true) :
    (searchMode w 53 mode).unresolved = 0 := by
  apply Worklist.sound (filter cache) _ w 53 mode _ _ _ h
  rw [filter_eq cache checked]
  exact WitegSingleExceptions.necessary

#print axioms single
end E1052H3Ced9.WorklistCache
