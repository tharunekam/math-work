import FieldExceptionalSixJoin
import ExceptionalSinglePool5370
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded word)
open Signature Signature.Data Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option maxMemory 5500

private def mask5370 (a b : Fin pool5370.length) : Nat :=
  [0,1,4,16,16,0,0,0,16,4,0,16,0,0,0,0,1,16,0,0,0,0,16,1,0,0,0,0,0,4,0,0,0,0,0,0].getD (a.val*6+b.val) 0

private theorem pair5370_0_1 (l : Fin 5) :
    allowed (mask5370 0 1) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 0) (pool5370.get 1) l) := by
  fin_cases l
  · exact Or.inl (by decide +kernel)
  · exact Or.inr Leaves.Data.blocked042
  · exact Or.inr Leaves.Data.blocked043
  · exact Or.inr Leaves.Data.blocked044
  · exact Or.inr Leaves.Data.blocked045

private theorem pair5370_0_2 (l : Fin 5) :
    allowed (mask5370 0 2) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 0) (pool5370.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked046
  · exact Or.inr Leaves.Data.blocked047
  · exact Or.inl (by decide +kernel)
  · exact Or.inr Leaves.Data.blocked048
  · exact Or.inr Leaves.Data.blocked049

private theorem pair5370_0_3 (l : Fin 5) :
    allowed (mask5370 0 3) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 0) (pool5370.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked050
  · exact Or.inr Leaves.Data.blocked051
  · exact Or.inr Leaves.Data.blocked052
  · exact Or.inr Leaves.Data.blocked053
  · exact Or.inl (by decide +kernel)

private theorem pair5370_0_4 (l : Fin 5) :
    allowed (mask5370 0 4) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 0) (pool5370.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked054
  · exact Or.inr Leaves.Data.blocked055
  · exact Or.inr Leaves.Data.blocked056
  · exact Or.inr Leaves.Data.blocked057
  · exact Or.inl (by decide +kernel)

private theorem pair5370_0_5 (l : Fin 5) :
    allowed (mask5370 0 5) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 0) (pool5370.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked058
  · exact Or.inr Leaves.Data.blocked059
  · exact Or.inr Leaves.Data.blocked060
  · exact Or.inr Leaves.Data.blocked061
  · exact Or.inr Leaves.Data.blocked062

private theorem pair5370_1_2 (l : Fin 5) :
    allowed (mask5370 1 2) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 1) (pool5370.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked063
  · exact Or.inr Leaves.Data.blocked064
  · exact Or.inr Leaves.Data.blocked065
  · exact Or.inr Leaves.Data.blocked066
  · exact Or.inl (by decide +kernel)

private theorem pair5370_1_3 (l : Fin 5) :
    allowed (mask5370 1 3) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 1) (pool5370.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked067
  · exact Or.inr Leaves.Data.blocked068
  · exact Or.inl (by decide +kernel)
  · exact Or.inr Leaves.Data.blocked069
  · exact Or.inr Leaves.Data.blocked070

private theorem pair5370_1_4 (l : Fin 5) :
    allowed (mask5370 1 4) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 1) (pool5370.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked071
  · exact Or.inr Leaves.Data.blocked072
  · exact Or.inr Leaves.Data.blocked073
  · exact Or.inr Leaves.Data.blocked074
  · exact Or.inr Leaves.Data.blocked075

private theorem pair5370_1_5 (l : Fin 5) :
    allowed (mask5370 1 5) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 1) (pool5370.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked076
  · exact Or.inr Leaves.Data.blocked077
  · exact Or.inr Leaves.Data.blocked078
  · exact Or.inr Leaves.Data.blocked079
  · exact Or.inl (by decide +kernel)

private theorem pair5370_2_3 (l : Fin 5) :
    allowed (mask5370 2 3) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 2) (pool5370.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked080
  · exact Or.inr Leaves.Data.blocked081
  · exact Or.inr Leaves.Data.blocked082
  · exact Or.inr Leaves.Data.blocked083
  · exact Or.inr Leaves.Data.blocked084

private theorem pair5370_2_4 (l : Fin 5) :
    allowed (mask5370 2 4) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 2) (pool5370.get 4) l) := by
  fin_cases l
  · exact Or.inl (by decide +kernel)
  · exact Or.inr Leaves.Data.blocked085
  · exact Or.inr Leaves.Data.blocked086
  · exact Or.inr Leaves.Data.blocked087
  · exact Or.inr Leaves.Data.blocked088

private theorem pair5370_2_5 (l : Fin 5) :
    allowed (mask5370 2 5) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 2) (pool5370.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked089
  · exact Or.inr Leaves.Data.blocked090
  · exact Or.inr Leaves.Data.blocked091
  · exact Or.inr Leaves.Data.blocked092
  · exact Or.inl (by decide +kernel)

private theorem pair5370_3_4 (l : Fin 5) :
    allowed (mask5370 3 4) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 3) (pool5370.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked093
  · exact Or.inr Leaves.Data.blocked094
  · exact Or.inr Leaves.Data.blocked095
  · exact Or.inr Leaves.Data.blocked096
  · exact Or.inl (by decide +kernel)

private theorem pair5370_3_5 (l : Fin 5) :
    allowed (mask5370 3 5) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 3) (pool5370.get 5) l) := by
  fin_cases l
  · exact Or.inl (by decide +kernel)
  · exact Or.inr Leaves.Data.blocked097
  · exact Or.inr Leaves.Data.blocked098
  · exact Or.inr Leaves.Data.blocked099
  · exact Or.inr Leaves.Data.blocked100

private theorem pair5370_4_5 (l : Fin 5) :
    allowed (mask5370 4 5) l=true ∨ Blocked 6 (pair word5370 (pool5370.get 4) (pool5370.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked101
  · exact Or.inr Leaves.Data.blocked102
  · exact Or.inl (by decide +kernel)
  · exact Or.inr Leaves.Data.blocked103
  · exact Or.inr Leaves.Data.blocked104

private theorem pairRule5370 (i j : Fin pool5370.length) (lt : i<j) (l : Fin 5) :
    allowed (mask5370 i j) l=true ∨ Blocked 6 (pair word5370 (pool5370.get i) (pool5370.get j) l) := by
  fin_cases i <;> fin_cases j <;>
    first | omega
          | exact pair5370_0_1 l
          | exact pair5370_0_2 l
          | exact pair5370_0_3 l
          | exact pair5370_0_4 l
          | exact pair5370_0_5 l
          | exact pair5370_1_2 l
          | exact pair5370_1_3 l
          | exact pair5370_1_4 l
          | exact pair5370_1_5 l
          | exact pair5370_2_3 l
          | exact pair5370_2_4 l
          | exact pair5370_2_5 l
          | exact pair5370_3_4 l
          | exact pair5370_3_5 l
          | exact pair5370_4_5 l

private theorem terminals5370 :
    ∀ i j k : Fin pool5370.length,i<j → j<k → ∀ u v z : Fin 5,
      allowed (mask5370 i j) u=true → allowed (mask5370 i k) v=true → allowed (mask5370 j k) z=true →
      impossibleNine (triple word5370 (pool5370.get i) (pool5370.get j) (pool5370.get k) u v z)=true := by
  decide +kernel
#print axioms terminals5370

theorem maximum_excluded_5370 : GlobalRootExcluded 6 (word 6 ⟨5370,by decide⟩) := by
  have same : word 6 ⟨5370,by decide⟩=word5370 := by decide +kernel
  rw [same]
  apply six_join pool5370 accepted5370 mask5370 ?_ (by decide +kernel) recognize_5370 singles5370
    pairRule5370 terminals5370
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
  exact ⟨j,Or.inl ⟨rfl,lo,hi⟩,e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5370
