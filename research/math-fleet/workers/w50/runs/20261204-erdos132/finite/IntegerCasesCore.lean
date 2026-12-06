import IntegerGramCore

namespace Erdos132.IntegerGram
open Erdos132.ReflectedPattern (Certificate factorsValid)

/-- Supplied integer slots can be checked independently of their generator. -/
def checkAt (n k : ℕ) (s : Certificate) (slots : List ℕ) : Bool :=
  factorsValid k s && (expression n k s).test slots

structure CheckedCase (n k : ℕ) where
  source : Certificate
  slots : List ℕ
  accepted : checkAt n k source slots=true

def bankWords {n k : ℕ} (bank : List (CheckedCase n k)) : List ℕ :=
  bank.map (fun r => r.source.word)

end Erdos132.IntegerGram
