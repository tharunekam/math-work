import FieldExceptionalSixJoin
import ExceptionalSinglePool5450
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded word)
open Signature Signature.Data Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option maxMemory 5500

private def mask5450 (a b : Fin pool5450.length) : Nat :=
  [0,0,0,0,0,0,16,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0].getD (a.val*7+b.val) 0

private theorem pair5450_0_1 (l : Fin 5) :
    allowed (mask5450 0 1) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 0) (pool5450.get 1) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked243
  · exact Or.inr Leaves.Data.blocked244
  · exact Or.inr Leaves.Data.blocked245
  · exact Or.inr Leaves.Data.blocked246
  · exact Or.inr Leaves.Data.blocked247

private theorem pair5450_0_2 (l : Fin 5) :
    allowed (mask5450 0 2) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 0) (pool5450.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked248
  · exact Or.inr Leaves.Data.blocked249
  · exact Or.inr Leaves.Data.blocked250
  · exact Or.inr Leaves.Data.blocked251
  · exact Or.inr Leaves.Data.blocked252

private theorem pair5450_0_3 (l : Fin 5) :
    allowed (mask5450 0 3) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 0) (pool5450.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked253
  · exact Or.inr Leaves.Data.blocked254
  · exact Or.inr Leaves.Data.blocked255
  · exact Or.inr Leaves.Data.blocked256
  · exact Or.inr Leaves.Data.blocked257

private theorem pair5450_0_4 (l : Fin 5) :
    allowed (mask5450 0 4) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 0) (pool5450.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked258
  · exact Or.inr Leaves.Data.blocked259
  · exact Or.inr Leaves.Data.blocked260
  · exact Or.inr Leaves.Data.blocked261
  · exact Or.inr Leaves.Data.blocked262

private theorem pair5450_0_5 (l : Fin 5) :
    allowed (mask5450 0 5) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 0) (pool5450.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked263
  · exact Or.inr Leaves.Data.blocked264
  · exact Or.inr Leaves.Data.blocked265
  · exact Or.inr Leaves.Data.blocked266
  · exact Or.inr Leaves.Data.blocked267

private theorem pair5450_0_6 (l : Fin 5) :
    allowed (mask5450 0 6) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 0) (pool5450.get 6) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked268
  · exact Or.inr Leaves.Data.blocked269
  · exact Or.inr Leaves.Data.blocked270
  · exact Or.inr Leaves.Data.blocked271
  · exact Or.inl (by decide +kernel)

private theorem pair5450_1_2 (l : Fin 5) :
    allowed (mask5450 1 2) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 1) (pool5450.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked272
  · exact Or.inr Leaves.Data.blocked273
  · exact Or.inr Leaves.Data.blocked274
  · exact Or.inr Leaves.Data.blocked275
  · exact Or.inr Leaves.Data.blocked276

private theorem pair5450_1_3 (l : Fin 5) :
    allowed (mask5450 1 3) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 1) (pool5450.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked277
  · exact Or.inr Leaves.Data.blocked278
  · exact Or.inr Leaves.Data.blocked279
  · exact Or.inr Leaves.Data.blocked280
  · exact Or.inr Leaves.Data.blocked281

private theorem pair5450_1_4 (l : Fin 5) :
    allowed (mask5450 1 4) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 1) (pool5450.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked282
  · exact Or.inr Leaves.Data.blocked283
  · exact Or.inr Leaves.Data.blocked284
  · exact Or.inr Leaves.Data.blocked285
  · exact Or.inr Leaves.Data.blocked286

private theorem pair5450_1_5 (l : Fin 5) :
    allowed (mask5450 1 5) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 1) (pool5450.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked287
  · exact Or.inr Leaves.Data.blocked288
  · exact Or.inr Leaves.Data.blocked289
  · exact Or.inr Leaves.Data.blocked290
  · exact Or.inr Leaves.Data.blocked291

private theorem pair5450_1_6 (l : Fin 5) :
    allowed (mask5450 1 6) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 1) (pool5450.get 6) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked292
  · exact Or.inr Leaves.Data.blocked293
  · exact Or.inr Leaves.Data.blocked294
  · exact Or.inr Leaves.Data.blocked295
  · exact Or.inl (by decide +kernel)

private theorem pair5450_2_3 (l : Fin 5) :
    allowed (mask5450 2 3) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 2) (pool5450.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked296
  · exact Or.inr Leaves.Data.blocked297
  · exact Or.inr Leaves.Data.blocked298
  · exact Or.inr Leaves.Data.blocked299
  · exact Or.inr Leaves.Data.blocked300

private theorem pair5450_2_4 (l : Fin 5) :
    allowed (mask5450 2 4) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 2) (pool5450.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked301
  · exact Or.inr Leaves.Data.blocked302
  · exact Or.inr Leaves.Data.blocked303
  · exact Or.inr Leaves.Data.blocked304
  · exact Or.inr Leaves.Data.blocked305

private theorem pair5450_2_5 (l : Fin 5) :
    allowed (mask5450 2 5) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 2) (pool5450.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked306
  · exact Or.inr Leaves.Data.blocked307
  · exact Or.inr Leaves.Data.blocked308
  · exact Or.inr Leaves.Data.blocked309
  · exact Or.inr Leaves.Data.blocked310

private theorem pair5450_2_6 (l : Fin 5) :
    allowed (mask5450 2 6) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 2) (pool5450.get 6) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked311
  · exact Or.inr Leaves.Data.blocked312
  · exact Or.inr Leaves.Data.blocked313
  · exact Or.inr Leaves.Data.blocked314
  · exact Or.inr Leaves.Data.blocked315

private theorem pair5450_3_4 (l : Fin 5) :
    allowed (mask5450 3 4) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 3) (pool5450.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked316
  · exact Or.inr Leaves.Data.blocked317
  · exact Or.inr Leaves.Data.blocked318
  · exact Or.inr Leaves.Data.blocked319
  · exact Or.inr Leaves.Data.blocked320

private theorem pair5450_3_5 (l : Fin 5) :
    allowed (mask5450 3 5) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 3) (pool5450.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked321
  · exact Or.inr Leaves.Data.blocked322
  · exact Or.inr Leaves.Data.blocked323
  · exact Or.inr Leaves.Data.blocked324
  · exact Or.inr Leaves.Data.blocked325

private theorem pair5450_3_6 (l : Fin 5) :
    allowed (mask5450 3 6) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 3) (pool5450.get 6) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked326
  · exact Or.inr Leaves.Data.blocked327
  · exact Or.inr Leaves.Data.blocked328
  · exact Or.inr Leaves.Data.blocked329
  · exact Or.inr Leaves.Data.blocked330

private theorem pair5450_4_5 (l : Fin 5) :
    allowed (mask5450 4 5) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 4) (pool5450.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked331
  · exact Or.inr Leaves.Data.blocked332
  · exact Or.inr Leaves.Data.blocked333
  · exact Or.inr Leaves.Data.blocked334
  · exact Or.inr Leaves.Data.blocked335

private theorem pair5450_4_6 (l : Fin 5) :
    allowed (mask5450 4 6) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 4) (pool5450.get 6) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked336
  · exact Or.inr Leaves.Data.blocked337
  · exact Or.inr Leaves.Data.blocked338
  · exact Or.inr Leaves.Data.blocked339
  · exact Or.inr Leaves.Data.blocked340

private theorem pair5450_5_6 (l : Fin 5) :
    allowed (mask5450 5 6) l=true ∨ Blocked 6 (pair word5450 (pool5450.get 5) (pool5450.get 6) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked341
  · exact Or.inr Leaves.Data.blocked342
  · exact Or.inr Leaves.Data.blocked343
  · exact Or.inr Leaves.Data.blocked344
  · exact Or.inr Leaves.Data.blocked345

private theorem pairRule5450 (i j : Fin pool5450.length) (lt : i<j) (l : Fin 5) :
    allowed (mask5450 i j) l=true ∨ Blocked 6 (pair word5450 (pool5450.get i) (pool5450.get j) l) := by
  fin_cases i <;> fin_cases j <;>
    first | omega
          | exact pair5450_0_1 l
          | exact pair5450_0_2 l
          | exact pair5450_0_3 l
          | exact pair5450_0_4 l
          | exact pair5450_0_5 l
          | exact pair5450_0_6 l
          | exact pair5450_1_2 l
          | exact pair5450_1_3 l
          | exact pair5450_1_4 l
          | exact pair5450_1_5 l
          | exact pair5450_1_6 l
          | exact pair5450_2_3 l
          | exact pair5450_2_4 l
          | exact pair5450_2_5 l
          | exact pair5450_2_6 l
          | exact pair5450_3_4 l
          | exact pair5450_3_5 l
          | exact pair5450_3_6 l
          | exact pair5450_4_5 l
          | exact pair5450_4_6 l
          | exact pair5450_5_6 l

private theorem terminals5450 :
    ∀ i j k : Fin pool5450.length,i<j → j<k → ∀ u v z : Fin 5,
      allowed (mask5450 i j) u=true → allowed (mask5450 i k) v=true → allowed (mask5450 j k) z=true →
      impossibleNine (triple word5450 (pool5450.get i) (pool5450.get j) (pool5450.get k) u v z)=true := by
  decide +kernel
#print axioms terminals5450

theorem maximum_excluded_5450 : GlobalRootExcluded 6 (word 6 ⟨5450,by decide⟩) := by
  have same : word 6 ⟨5450,by decide⟩=word5450 := by decide +kernel
  rw [same]
  apply six_join pool5450 accepted5450 mask5450 ?_ (by decide +kernel) recognize_5450 singles5450
    pairRule5450 terminals5450
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
  exact ⟨j,Or.inl ⟨rfl,lo,hi⟩,e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5450
