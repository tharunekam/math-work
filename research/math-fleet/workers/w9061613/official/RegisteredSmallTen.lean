import RegisteredTenFour
import TenOrdinaryFamilies
import TenRing
import ThirtyRegistered
namespace PentominoPhysicalZones
open PentominoHoleExclusions

theorem ten_nonzero {n : Nat} (large : 30≤n) (phase : n%6≠0) : ConstrainedExcluded n 10 := by
  by_cases four : n%6=4
  · exact registered_ten_four large four
  · exact ordinary_ten_families large ⟨phase,four⟩

theorem registered_small_ten : ∀ n∈([20,25,30,35,40,45] : List Nat), ConstrainedExcluded n 10 := by
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · exact PentominoTen.Physical.exclude20
  · exact PentominoTen.Physical.exclude25
  · exact PentominoThirty.registered_ten30
  · exact registered_ten35
  · exact registered_ten40
  · exact registered_ten45

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.ten_nonzero
#print axioms PentominoPhysicalZones.registered_small_ten
