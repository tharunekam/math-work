module
prelude
public import SquarePeriod
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
import Init.Omega
import Init.RCases
@[expose] public section
namespace A154258.SquareProgression
open A154258.FiftyCore

def blocked (c : Nat) : Bool := decide ((c%2=0 ∨ c%3=0 ∨ c%7=0 ∨ c%23=0) ∧
  c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 7 ∧ c ≠ 23)

def atIndex (r i : Nat) : Bool :=
  blocked ((r+966-((residues 966 i).1 ^ 2)%966)%966)

theorem profile142 : ∀ i : Fin 48, atIndex 142 i.val = true := by decide
theorem profile427 : ∀ i : Fin 48, atIndex 427 i.val = true := by decide
theorem profile667 : ∀ i : Fin 48, atIndex 667 i.val = true := by decide
theorem profile855 : ∀ i : Fin 48, atIndex 855 i.val = true := by decide
theorem profile952 : ∀ i : Fin 48, atIndex 952 i.val = true := by decide

end A154258.SquareProgression
#print axioms A154258.SquareProgression.profile142
#print axioms A154258.SquareProgression.profile427
#print axioms A154258.SquareProgression.profile667
#print axioms A154258.SquareProgression.profile855
#print axioms A154258.SquareProgression.profile952
