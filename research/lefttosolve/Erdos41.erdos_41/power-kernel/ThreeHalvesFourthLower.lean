module
prelude
public import RationalPowerOrder
public import ThreeHalvesZero

@[expose] public section
namespace Erdos41.ThreeHalvesFourthLower
open RationalPowerOrder ThreeHalvesZero

def a : List Nat := [floorValue 20,floorValue 23,floorValue 25,floorValue 34]
def b : List Nat := [floorValue 26,floorValue 26,floorValue 31,floorValue 33]

theorem collision : a.sum=1010537 ∧ b.sum=1010537 ∧ ¬a.Perm b := by decide

private theorem image_support (m : Nat) (indices : List Nat)
    (high : ∀ i∈indices, m≤i) :
    ∀ v∈indices.map floorValue, tail floorValue m v := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact ⟨i,high i hi,rfl⟩

/-- Every m≤20 fails fourth-order uniqueness by the two quadruples summing
to 1,010,537. One of the quadruples has a repeated index. -/
theorem before_twenty_one (m : Nat) (small : m≤20) :
    ¬ BH 4 (tail floorValue m) := by
  intro unique
  have ha : ∀ v∈a, tail floorValue m v := by
    apply image_support m [20,23,25,34]
    intro i hi
    simp at hi
    omega
  have hb : ∀ v∈b, tail floorValue m v := by
    apply image_support m [26,26,31,33]
    intro i hi
    simp at hi
    omega
  exact collision.2.2 (unique a b ha hb rfl rfl (collision.1.trans collision.2.1.symm))

end Erdos41.ThreeHalvesFourthLower
#print axioms Erdos41.ThreeHalvesFourthLower.before_twenty_one
