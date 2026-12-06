import IntegerGramCore

namespace Erdos132.IntegerGram
open Erdos132.ReflectedPattern (Certificate factorsValid)

/-- Supplied integer slots can be checked independently of their generator. -/
def checkAt (n k : Nat) (s : Certificate) (slots : List Nat) : Bool :=
  factorsValid k s && (expression n k s).test slots

structure CheckedCase (n k : Nat) where
  source : Certificate
  slots : List Nat
  accepted : checkAt n k source slots=true

def bankWords {n k : Nat} (bank : List (CheckedCase n k)) : List Nat :=
  bank.map (fun r => r.source.word)

end Erdos132.IntegerGram
