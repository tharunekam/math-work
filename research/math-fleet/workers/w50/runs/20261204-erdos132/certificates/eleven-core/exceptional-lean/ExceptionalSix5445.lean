import FieldExceptionalSixJoin
import ExceptionalSinglePool5445
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded word)
open Signature Signature.Data Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option maxMemory 5500

private def mask5445 (a b : Fin pool5445.length) : Nat :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0].getD (a.val*6+b.val) 0

private theorem pair5445_0_1 (l : Fin 5) :
    allowed (mask5445 0 1) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 0) (pool5445.get 1) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked162
  · exact Or.inr Leaves.Data.blocked163
  · exact Or.inr Leaves.Data.blocked164
  · exact Or.inr Leaves.Data.blocked165
  · exact Or.inr Leaves.Data.blocked166

private theorem pair5445_0_2 (l : Fin 5) :
    allowed (mask5445 0 2) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 0) (pool5445.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked167
  · exact Or.inr Leaves.Data.blocked168
  · exact Or.inr Leaves.Data.blocked169
  · exact Or.inr Leaves.Data.blocked170
  · exact Or.inr Leaves.Data.blocked171

private theorem pair5445_0_3 (l : Fin 5) :
    allowed (mask5445 0 3) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 0) (pool5445.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked172
  · exact Or.inr Leaves.Data.blocked173
  · exact Or.inr Leaves.Data.blocked174
  · exact Or.inr Leaves.Data.blocked175
  · exact Or.inr Leaves.Data.blocked176

private theorem pair5445_0_4 (l : Fin 5) :
    allowed (mask5445 0 4) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 0) (pool5445.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked177
  · exact Or.inr Leaves.Data.blocked178
  · exact Or.inr Leaves.Data.blocked179
  · exact Or.inr Leaves.Data.blocked180
  · exact Or.inr Leaves.Data.blocked181

private theorem pair5445_0_5 (l : Fin 5) :
    allowed (mask5445 0 5) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 0) (pool5445.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked182
  · exact Or.inr Leaves.Data.blocked183
  · exact Or.inr Leaves.Data.blocked184
  · exact Or.inr Leaves.Data.blocked185
  · exact Or.inr Leaves.Data.blocked186

private theorem pair5445_1_2 (l : Fin 5) :
    allowed (mask5445 1 2) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 1) (pool5445.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked187
  · exact Or.inr Leaves.Data.blocked188
  · exact Or.inr Leaves.Data.blocked189
  · exact Or.inr Leaves.Data.blocked190
  · exact Or.inr Leaves.Data.blocked191

private theorem pair5445_1_3 (l : Fin 5) :
    allowed (mask5445 1 3) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 1) (pool5445.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked192
  · exact Or.inr Leaves.Data.blocked193
  · exact Or.inr Leaves.Data.blocked194
  · exact Or.inr Leaves.Data.blocked195
  · exact Or.inr Leaves.Data.blocked196

private theorem pair5445_1_4 (l : Fin 5) :
    allowed (mask5445 1 4) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 1) (pool5445.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked197
  · exact Or.inr Leaves.Data.blocked198
  · exact Or.inr Leaves.Data.blocked199
  · exact Or.inr Leaves.Data.blocked200
  · exact Or.inr Leaves.Data.blocked201

private theorem pair5445_1_5 (l : Fin 5) :
    allowed (mask5445 1 5) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 1) (pool5445.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked202
  · exact Or.inr Leaves.Data.blocked203
  · exact Or.inr Leaves.Data.blocked204
  · exact Or.inr Leaves.Data.blocked205
  · exact Or.inr Leaves.Data.blocked206

private theorem pair5445_2_3 (l : Fin 5) :
    allowed (mask5445 2 3) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 2) (pool5445.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked207
  · exact Or.inr Leaves.Data.blocked208
  · exact Or.inr Leaves.Data.blocked209
  · exact Or.inr Leaves.Data.blocked210
  · exact Or.inr Leaves.Data.blocked211

private theorem pair5445_2_4 (l : Fin 5) :
    allowed (mask5445 2 4) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 2) (pool5445.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked212
  · exact Or.inr Leaves.Data.blocked213
  · exact Or.inr Leaves.Data.blocked214
  · exact Or.inr Leaves.Data.blocked215
  · exact Or.inr Leaves.Data.blocked216

private theorem pair5445_2_5 (l : Fin 5) :
    allowed (mask5445 2 5) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 2) (pool5445.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked217
  · exact Or.inr Leaves.Data.blocked218
  · exact Or.inr Leaves.Data.blocked219
  · exact Or.inr Leaves.Data.blocked220
  · exact Or.inr Leaves.Data.blocked221

private theorem pair5445_3_4 (l : Fin 5) :
    allowed (mask5445 3 4) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 3) (pool5445.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked222
  · exact Or.inr Leaves.Data.blocked223
  · exact Or.inr Leaves.Data.blocked224
  · exact Or.inr Leaves.Data.blocked225
  · exact Or.inr Leaves.Data.blocked226

private theorem pair5445_3_5 (l : Fin 5) :
    allowed (mask5445 3 5) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 3) (pool5445.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked227
  · exact Or.inr Leaves.Data.blocked228
  · exact Or.inr Leaves.Data.blocked229
  · exact Or.inr Leaves.Data.blocked230
  · exact Or.inr Leaves.Data.blocked231

private theorem pair5445_4_5 (l : Fin 5) :
    allowed (mask5445 4 5) l=true ∨ Blocked 6 (pair word5445 (pool5445.get 4) (pool5445.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked232
  · exact Or.inr Leaves.Data.blocked233
  · exact Or.inr Leaves.Data.blocked234
  · exact Or.inr Leaves.Data.blocked235
  · exact Or.inr Leaves.Data.blocked236

private theorem pairRule5445 (i j : Fin pool5445.length) (lt : i<j) (l : Fin 5) :
    allowed (mask5445 i j) l=true ∨ Blocked 6 (pair word5445 (pool5445.get i) (pool5445.get j) l) := by
  fin_cases i <;> fin_cases j <;>
    first | omega
          | exact pair5445_0_1 l
          | exact pair5445_0_2 l
          | exact pair5445_0_3 l
          | exact pair5445_0_4 l
          | exact pair5445_0_5 l
          | exact pair5445_1_2 l
          | exact pair5445_1_3 l
          | exact pair5445_1_4 l
          | exact pair5445_1_5 l
          | exact pair5445_2_3 l
          | exact pair5445_2_4 l
          | exact pair5445_2_5 l
          | exact pair5445_3_4 l
          | exact pair5445_3_5 l
          | exact pair5445_4_5 l

private theorem terminals5445 :
    ∀ i j k : Fin pool5445.length,i<j → j<k → ∀ u v z : Fin 5,
      allowed (mask5445 i j) u=true → allowed (mask5445 i k) v=true → allowed (mask5445 j k) z=true →
      impossibleNine (triple word5445 (pool5445.get i) (pool5445.get j) (pool5445.get k) u v z)=true := by
  decide +kernel
#print axioms terminals5445

theorem maximum_excluded_5445 : GlobalRootExcluded 6 (word 6 ⟨5445,by decide⟩) := by
  have same : word 6 ⟨5445,by decide⟩=word5445 := by decide +kernel
  rw [same]
  apply six_join pool5445 accepted5445 mask5445 ?_ (by decide +kernel) recognize_5445 singles5445
    pairRule5445 terminals5445
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
  exact ⟨j,Or.inl ⟨rfl,lo,hi⟩,e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5445
