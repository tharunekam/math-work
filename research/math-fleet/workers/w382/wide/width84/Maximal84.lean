import Sparse33Logic

namespace Erdos142Interval90.Width84Maximal
open Erdos142Interval90.SparseMidpoint

def extremalWords : List Nat := [13842572834149895815733687, 13842572834149895815734727, 13842572834149895815767399, 17200459027541517818277101, 17426985044766671112121581, 17946592931834921762041069]

/-- All translations of the six extremal masks that fit inside the 90-site interval. -/
def placements : List Nat :=
  extremalWords.flatMap fun w => (List.range 7).map fun shift => w <<< shift

private def saturated (w : Nat) : Bool :=
  (List.range 90).all fun j => w.testBit j || !clean 90 (w ||| 2^j)

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem verification : placements.all (fun w =>
    (clean 90 w && decide ((List.range 90).countP w.testBit = 39)) && saturated w) = true := by
  decide +kernel

theorem catalogue_size : placements.length = 42 ∧ placements.Nodup := by decide +kernel

theorem placement_free {w : Nat} (member : w ∈ placements) : Free w.testBit 90 := by
  have good := List.all_eq_true.mp verification w member
  exact free_of_clean (Bool.and_eq_true.mp (Bool.and_eq_true.mp good).1).1

/-- A free 90-site board containing one of these masks has exactly its selected coordinates. -/
theorem maximal {s : Nat → Bool} {w : Nat} (member : w ∈ placements)
    (free : Free s 90) (present : Known s 90 w) :
    (∀ j < 90, s j = w.testBit j) ∧ (List.range 90).countP s = 39 := by
  obtain ⟨checked, locked⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp verification w member)
  have qty : (List.range 90).countP w.testBit = 39 := of_decide_eq_true (Bool.and_eq_true.mp checked).2
  have exactSites (j : Nat) (inside : j < 90) : s j = w.testBit j := by
    cases bit : w.testBit j with
    | true => exact (present j bit).2
    | false =>
      cases on : s j with
      | false => rfl
      | true =>
        have cleanMore := clean_of_known free (extend_known present inside on)
        have blocked := List.all_eq_true.mp locked j (List.mem_range.mpr inside)
        simp [bit, cleanMore] at blocked
  refine ⟨exactSites, ?_⟩
  calc
    (List.range 90).countP s = (List.range 90).countP w.testBit := by
      apply List.countP_congr
      intro j inside
      exact exactSites j (List.mem_range.mp inside)
    _ = 39 := qty

#print axioms catalogue_size
#print axioms placement_free
#print axioms maximal
end Erdos142Interval90.Width84Maximal
