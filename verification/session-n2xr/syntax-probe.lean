import Init
namespace AliasProbe
private abbrev AA := @Nat.add_le_add_left
example {a b : Nat} (h : a <= b) : 3 + a <= 3 + b := by
  simpa [Nat.add_comm] using AA h 3
example : (True -> True) := fun h => h
example (a : Nat) : a <= a := by exact Nat.le_refl a
example (a b : Nat) (h : a = b) : b = a := by rw [<- h]
private def aFunction (n : Nat) : Nat := n + 1
private abbrev AB := aFunction
example (n : Nat) : AB n = n + 1 := by simp only [AB, aFunction]
end AliasProbe
