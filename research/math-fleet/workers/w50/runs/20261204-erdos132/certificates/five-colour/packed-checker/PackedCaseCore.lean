import PackedEvaluationCore
import IntegerGramCore

namespace Erdos132.FiveColourPacking
open Erdos132.ReflectedPattern (Certificate factorsValid)

def caseChecked (n k : Nat) (s : Certificate) : Bool :=
  factorsValid k s && trial (Erdos132.IntegerGram.expression n k s)

end Erdos132.FiveColourPacking
