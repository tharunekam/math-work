import Std.Tactic

namespace FleetHelpers.SeventeenLow

/-- The number of pairs between three classes of total size at most fourteen. -/
private theorem finite_three_classes :
    ∀ a b c : Fin 15, 3 * (a.val * b.val + a.val * c.val + b.val * c.val) ≤
      (a.val + b.val + c.val) * (a.val + b.val + c.val) := by
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 0 in
  decide

theorem three_classes (a b c : Nat) (h : a + b + c ≤ 14) :
    a * b + a * c + b * c ≤ (a + b + c) * (a + b + c) / 3 := by
  let aa : Fin 15 := ⟨a, by omega⟩
  let bb : Fin 15 := ⟨b, by omega⟩
  let cc : Fin 15 := ⟨c, by omega⟩
  have hh := finite_three_classes aa bb cc
  change 3 * (a * b + a * c + b * c) ≤ (a + b + c) * (a + b + c) at hh
  omega

/-- Fourteen common low neighbours force too many old triples with exactly one outsider. -/
theorem one_outsider_lower (f0 f1 f2 f3 i j k : Nat)
    (edges : f0 + f1 + f2 + f3 = 396) (inside : f0 ≤ 220)
    (degrees : f1 + 2 * f2 + 3 * f3 = 174 + j + 2 * k)
    (holes : i + j + k = 17) : 161 + i + f3 ≤ f1 + k := by
  omega

theorem no_fourteen (f0 f1 f2 f3 i j k a b c : Nat)
    (edges : f0 + f1 + f2 + f3 = 396) (inside : f0 ≤ 220)
    (degrees : f1 + 2 * f2 + 3 * f3 = 174 + j + 2 * k)
    (holes : i + j + k = 17) (capacity : 2 * i + j ≤ 14) (outer : k ≤ 6)
    (groups : a + b + c = j)
    (support : f1 ≤ 91 + 3 * i + (a * b + a * c + b * c)) : False := by
  have lo := one_outsider_lower f0 f1 f2 f3 i j k edges inside degrees holes
  have hx := three_classes a b c (by omega)
  rw [groups] at hx
  have upper : f1 ≤ 91 + 3 * i + j * j / 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at upper holes capacity <;> omega

end FleetHelpers.SeventeenLow
#print axioms FleetHelpers.SeventeenLow.three_classes
#print axioms FleetHelpers.SeventeenLow.one_outsider_lower
#print axioms FleetHelpers.SeventeenLow.no_fourteen
