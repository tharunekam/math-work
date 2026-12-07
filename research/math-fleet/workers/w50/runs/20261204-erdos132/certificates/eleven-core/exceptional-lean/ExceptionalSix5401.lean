import FieldExceptionalSixJoin
import ExceptionalSinglePool5401
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded word)
open Signature Signature.Data Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option maxMemory 5500

private def mask5401 (a b : Fin pool5401.length) : Nat :=
  [0,16,16,0,0,16,0,0,0].getD (a.val*3+b.val) 0

private theorem pair5401_0_1 (l : Fin 5) :
    allowed (mask5401 0 1) l=true ∨ Blocked 6 (pair word5401 (pool5401.get 0) (pool5401.get 1) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked131
  · exact Or.inr Leaves.Data.blocked132
  · exact Or.inr Leaves.Data.blocked133
  · exact Or.inr Leaves.Data.blocked134
  · exact Or.inl (by decide +kernel)

private theorem pair5401_0_2 (l : Fin 5) :
    allowed (mask5401 0 2) l=true ∨ Blocked 6 (pair word5401 (pool5401.get 0) (pool5401.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked135
  · exact Or.inr Leaves.Data.blocked136
  · exact Or.inr Leaves.Data.blocked137
  · exact Or.inr Leaves.Data.blocked138
  · exact Or.inl (by decide +kernel)

private theorem pair5401_1_2 (l : Fin 5) :
    allowed (mask5401 1 2) l=true ∨ Blocked 6 (pair word5401 (pool5401.get 1) (pool5401.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked139
  · exact Or.inr Leaves.Data.blocked140
  · exact Or.inr Leaves.Data.blocked141
  · exact Or.inr Leaves.Data.blocked142
  · exact Or.inl (by decide +kernel)

private theorem pairRule5401 (i j : Fin pool5401.length) (lt : i<j) (l : Fin 5) :
    allowed (mask5401 i j) l=true ∨ Blocked 6 (pair word5401 (pool5401.get i) (pool5401.get j) l) := by
  fin_cases i <;> fin_cases j <;>
    first | omega
          | exact pair5401_0_1 l
          | exact pair5401_0_2 l
          | exact pair5401_1_2 l

private theorem terminals5401 :
    ∀ i j k : Fin pool5401.length,i<j → j<k → ∀ u v z : Fin 5,
      allowed (mask5401 i j) u=true → allowed (mask5401 i k) v=true → allowed (mask5401 j k) z=true →
      impossibleNine (triple word5401 (pool5401.get i) (pool5401.get j) (pool5401.get k) u v z)=true := by
  decide +kernel
#print axioms terminals5401

theorem maximum_excluded_5401 : GlobalRootExcluded 6 (word 6 ⟨5401,by decide⟩) := by
  have same : word 6 ⟨5401,by decide⟩=word5401 := by decide +kernel
  rw [same]
  apply six_join pool5401 accepted5401 mask5401 ?_ (by decide +kernel) recognize_5401 singles5401
    pairRule5401 terminals5401
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
  exact ⟨j,Or.inl ⟨rfl,lo,hi⟩,e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5401
