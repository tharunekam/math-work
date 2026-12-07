prelude
import FleetHelpers.MarkedRows.Core

namespace FleetHelpers.MarkedRows
open FleetHelpers.MarkedExamples
noncomputable section

private theorem rowsAt (H : Family) (xs : List Nat) (ok : (sumRows H xs).1 = true)
    (i : Nat) (hi : i ∈ xs) : (rowValue H i).1 = true := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    have good : (rowValue H x).1 = true ∧ (sumRows H xs).1 = true :=
      Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp hi with eq | rest
    · exact eq ▸ good.1
    · exact ih good.2 rest

theorem rowAt {H : Family} {e p i : Nat} (h : certified H e p)
    (hi : i ∈ List.range H.order) : (rowValue H i).1 = true :=
  rowsAt H _ (congrArg Prod.fst h.2) i hi

theorem tripleAt {H : Family} {e p i j k : Nat} (h : certified H e p)
    (hi : i ∈ List.range H.order) (hj : j ∈ List.range H.order)
    (hk : k ∈ List.range H.order) :
    (edge H i j k == edge H i k j &&
      (!edge H i j k || (i != j && j != k && i != k &&
        (link H i j &&& link H i k &&& link H j k) == 0))) = true := by
  have r := rowAt h hi
  unfold rowValue at r
  have pair := List.all_eq_true.mp r j hj
  simp only [Bool.and_eq_true] at pair
  apply List.all_eq_true.mp _ k hk
  first | exact pair.2 | exact pair.2.2 | exact pair.2.2.2

/-- An actual triple has no fourth vertex in its three pair links. -/
theorem noCommonLink {H : Family} {e p i j k : Nat} (h : certified H e p)
    (hi : i ∈ List.range H.order) (hj : j ∈ List.range H.order)
    (hk : k ∈ List.range H.order) (present : edge H i j k = true) :
    link H i j &&& link H i k &&& link H j k = 0 := by
  have facts := tripleAt h hi hj hk
  simp only [present, Bool.not_true, Bool.false_or, Bool.and_eq_true] at facts
  apply eq_of_beq
  first | exact facts.2.2.2.2 | exact facts.2.2 | exact facts.2 | exact facts.2.2.2

theorem markedPair {H : Family} {e p i j : Nat} (h : certified H e p)
    (hi : i ∈ List.range H.order) (hj : j ∈ List.range H.order)
    (mi : H.destinations.testBit i = true) (mj : H.destinations.testBit j = true) :
    edge H H.centre i j = false := by
  have r := rowAt h hi
  unfold rowValue at r
  have pair := List.all_eq_true.mp r j hj
  simp only [Bool.and_eq_true, mi, mj, Bool.not_true, Bool.false_or] at pair
  cases hbit : edge H H.centre i j
  · rfl
  · simp only [hbit, Bool.not_true, Bool.false_eq_true, and_false, false_and] at pair

end
end FleetHelpers.MarkedRows

#print axioms FleetHelpers.MarkedRows.noCommonLink
#print axioms FleetHelpers.MarkedRows.markedPair
