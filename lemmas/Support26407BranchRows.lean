prelude
import Support26407BranchY23Absent
import Support26407BranchY23Present
import Support26407BranchY27Absent
import Support26407BranchY27Present

namespace Support26407BranchRows
open Support26407FirstCheck Support26407BranchValues Support26407BranchPartition

def pivot : Nat := 440532991

def present : Bool → List Nat
  | false => []
  | true => [pivot]

def absent : Bool → List Nat
  | false => [pivot]
  | true => []

def row : Nat → Bool → Row
  | 23, false => Support26407BranchY23Absent.row
  | 23, true => Support26407BranchY23Present.row
  | 27, false => Support26407BranchY27Absent.row
  | 27, true => Support26407BranchY27Present.row
  | m, _ => {mask := m, prices := [], divisors := [], trials := []}

theorem checked (m : Nat) (hm : m=23 ∨ m=27) (seen : Bool) :
    Checked (known .y m (present seen)) (forbid .y (present seen) (absent seen)) (row m seen) seen := by
  rcases hm with rfl | rfl <;> cases seen
  · exact Support26407BranchY23Absent.checked
  · exact Support26407BranchY23Present.checked
  · exact Support26407BranchY27Absent.checked
  · exact Support26407BranchY27Present.checked

theorem core_nodup (m : Nat) (hm : m=23 ∨ m=27) (seen : Bool) :
    (known .y m (present seen)).Nodup := by
  rcases hm with rfl | rfl <;> cases seen <;> decide +kernel

theorem row_mask (m : Nat) (hm : m=23 ∨ m=27) (seen : Bool) :
    (row m seen).mask=m := by
  rcases hm with rfl | rfl <;> cases seen <;> rfl

#print axioms checked
#print axioms core_nodup
end Support26407BranchRows
