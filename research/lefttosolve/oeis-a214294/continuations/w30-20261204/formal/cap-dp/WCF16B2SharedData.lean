import SharedMoves
import WCF16B2Data

/-! The 96 starting weighted image obligations of the complete height-16 envelope. -/
namespace CapDP.Packed.WCF16B2.Shared
abbrev Work := CapDP.SharedMoves.Task

def task (j used extra : Nat) : Work := ⟨root j used,root (j+1) (used+extra),0,extra⟩

def column (j : Nat) : List Work :=
  [task j 0 0,task j 0 1,task j 0 2,task j 1 0,task j 1 1,task j 2 0]

def allColumns : List Work := (List.range 16).flatMap column

theorem in_column (j used extra : Nat) (budget : used+extra≤2) : task j used extra∈column j := by
  have pairs : (used=0 ∧ extra=0) ∨ (used=0 ∧ extra=1) ∨ (used=0 ∧ extra=2) ∨
      (used=1 ∧ extra=0) ∨ (used=1 ∧ extra=1) ∨ (used=2 ∧ extra=0) := by omega
  rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [column]

theorem in_all (j used extra : Nat) (hj : j<16) (budget : used+extra≤2) :
    task j used extra∈allColumns :=
  List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,in_column j used extra budget⟩

end CapDP.Packed.WCF16B2.Shared
