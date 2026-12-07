import FieldExceptionalSixJoin
import ExceptionalSinglePool5364
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded word)
open Signature Signature.Data Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option maxMemory 5500

private def mask5364 (a b : Fin pool5364.length) : Nat :=
  [0,16,16,0,0,16,0,0,0].getD (a.val*3+b.val) 0

private theorem pair5364_0_1 (l : Fin 5) :
    allowed (mask5364 0 1) l=true ∨ Blocked 6 (pair word5364 (pool5364.get 0) (pool5364.get 1) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked024
  · exact Or.inr Leaves.Data.blocked025
  · exact Or.inr Leaves.Data.blocked026
  · exact Or.inr Leaves.Data.blocked027
  · exact Or.inl (by decide +kernel)

private theorem pair5364_0_2 (l : Fin 5) :
    allowed (mask5364 0 2) l=true ∨ Blocked 6 (pair word5364 (pool5364.get 0) (pool5364.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked028
  · exact Or.inr Leaves.Data.blocked029
  · exact Or.inr Leaves.Data.blocked030
  · exact Or.inr Leaves.Data.blocked031
  · exact Or.inl (by decide +kernel)

private theorem pair5364_1_2 (l : Fin 5) :
    allowed (mask5364 1 2) l=true ∨ Blocked 6 (pair word5364 (pool5364.get 1) (pool5364.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked032
  · exact Or.inr Leaves.Data.blocked033
  · exact Or.inr Leaves.Data.blocked034
  · exact Or.inr Leaves.Data.blocked035
  · exact Or.inl (by decide +kernel)

private theorem pairRule5364 (i j : Fin pool5364.length) (lt : i<j) (l : Fin 5) :
    allowed (mask5364 i j) l=true ∨ Blocked 6 (pair word5364 (pool5364.get i) (pool5364.get j) l) := by
  fin_cases i <;> fin_cases j <;>
    first | omega
          | exact pair5364_0_1 l
          | exact pair5364_0_2 l
          | exact pair5364_1_2 l

private theorem terminals5364 :
    ∀ i j k : Fin pool5364.length,i<j → j<k → ∀ u v z : Fin 5,
      allowed (mask5364 i j) u=true → allowed (mask5364 i k) v=true → allowed (mask5364 j k) z=true →
      impossibleNine (triple word5364 (pool5364.get i) (pool5364.get j) (pool5364.get k) u v z)=true := by
  decide +kernel
#print axioms terminals5364

theorem maximum_excluded_5364 : GlobalRootExcluded 6 (word 6 ⟨5364,by decide⟩) := by
  have same : word 6 ⟨5364,by decide⟩=word5364 := by decide +kernel
  rw [same]
  apply six_join pool5364 accepted5364 mask5364 ?_ (by decide +kernel) recognize_5364 singles5364
    pairRule5364 terminals5364
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
  exact ⟨j,Or.inl ⟨rfl,lo,hi⟩,e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5364
