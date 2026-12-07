import FieldExceptionalSixJoin
import ExceptionalSinglePool5373
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded word)
open Signature Signature.Data Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option maxMemory 5500

private def mask5373 (a b : Fin pool5373.length) : Nat :=
  [0,4,0,0,0,0,0,0,0].getD (a.val*3+b.val) 0

private theorem pair5373_0_1 (l : Fin 5) :
    allowed (mask5373 0 1) l=true ∨ Blocked 6 (pair word5373 (pool5373.get 0) (pool5373.get 1) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked111
  · exact Or.inr Leaves.Data.blocked112
  · exact Or.inl (by decide +kernel)
  · exact Or.inr Leaves.Data.blocked113
  · exact Or.inr Leaves.Data.blocked114

private theorem pair5373_0_2 (l : Fin 5) :
    allowed (mask5373 0 2) l=true ∨ Blocked 6 (pair word5373 (pool5373.get 0) (pool5373.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked115
  · exact Or.inr Leaves.Data.blocked116
  · exact Or.inr Leaves.Data.blocked117
  · exact Or.inr Leaves.Data.blocked118
  · exact Or.inr Leaves.Data.blocked119

private theorem pair5373_1_2 (l : Fin 5) :
    allowed (mask5373 1 2) l=true ∨ Blocked 6 (pair word5373 (pool5373.get 1) (pool5373.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked120
  · exact Or.inr Leaves.Data.blocked121
  · exact Or.inr Leaves.Data.blocked122
  · exact Or.inr Leaves.Data.blocked123
  · exact Or.inr Leaves.Data.blocked124

private theorem pairRule5373 (i j : Fin pool5373.length) (lt : i<j) (l : Fin 5) :
    allowed (mask5373 i j) l=true ∨ Blocked 6 (pair word5373 (pool5373.get i) (pool5373.get j) l) := by
  fin_cases i <;> fin_cases j <;>
    first | omega
          | exact pair5373_0_1 l
          | exact pair5373_0_2 l
          | exact pair5373_1_2 l

private theorem terminals5373 :
    ∀ i j k : Fin pool5373.length,i<j → j<k → ∀ u v z : Fin 5,
      allowed (mask5373 i j) u=true → allowed (mask5373 i k) v=true → allowed (mask5373 j k) z=true →
      impossibleNine (triple word5373 (pool5373.get i) (pool5373.get j) (pool5373.get k) u v z)=true := by
  decide +kernel
#print axioms terminals5373

theorem maximum_excluded_5373 : GlobalRootExcluded 6 (word 6 ⟨5373,by decide⟩) := by
  have same : word 6 ⟨5373,by decide⟩=word5373 := by decide +kernel
  rw [same]
  apply six_join pool5373 accepted5373 mask5373 ?_ (by decide +kernel) recognize_5373 singles5373
    pairRule5373 terminals5373
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
  exact ⟨j,Or.inl ⟨rfl,lo,hi⟩,e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5373
