import ReflectedGramCore

namespace Erdos132.ReflectedBank
open Erdos132.ReflectedPattern

def containsAll (n k : Nat) [NeZero k] (s : Certificate) : Bool :=
  decide (∀ c : Fin k, ∃ i j : Fin n, i < j ∧
    Fin.ofNat k (digit n s.word i.val j.val) = c)

def verified (n k : Nat) [NeZero k] (bank : List Certificate) : Bool :=
  bank.all fun s => checked n k s && containsAll n k s

end Erdos132.ReflectedBank
