import FieldExceptionalSixJoin
import ExceptionalSinglePool5469
import DenseSixRetained

namespace Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded word)
open Signature Signature.Data Leaves
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option maxMemory 5500

private def mask5469 (a b : Fin pool5469.length) : Nat :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0].getD (a.val*6+b.val) 0

private theorem pair5469_0_1 (l : Fin 5) :
    allowed (mask5469 0 1) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 0) (pool5469.get 1) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked358
  · exact Or.inr Leaves.Data.blocked359
  · exact Or.inr Leaves.Data.blocked360
  · exact Or.inr Leaves.Data.blocked361
  · exact Or.inr Leaves.Data.blocked362

private theorem pair5469_0_2 (l : Fin 5) :
    allowed (mask5469 0 2) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 0) (pool5469.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked363
  · exact Or.inr Leaves.Data.blocked364
  · exact Or.inr Leaves.Data.blocked365
  · exact Or.inr Leaves.Data.blocked366
  · exact Or.inr Leaves.Data.blocked367

private theorem pair5469_0_3 (l : Fin 5) :
    allowed (mask5469 0 3) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 0) (pool5469.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked368
  · exact Or.inr Leaves.Data.blocked369
  · exact Or.inr Leaves.Data.blocked370
  · exact Or.inr Leaves.Data.blocked371
  · exact Or.inr Leaves.Data.blocked372

private theorem pair5469_0_4 (l : Fin 5) :
    allowed (mask5469 0 4) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 0) (pool5469.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked373
  · exact Or.inr Leaves.Data.blocked374
  · exact Or.inr Leaves.Data.blocked375
  · exact Or.inr Leaves.Data.blocked376
  · exact Or.inr Leaves.Data.blocked377

private theorem pair5469_0_5 (l : Fin 5) :
    allowed (mask5469 0 5) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 0) (pool5469.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked378
  · exact Or.inr Leaves.Data.blocked379
  · exact Or.inr Leaves.Data.blocked380
  · exact Or.inr Leaves.Data.blocked381
  · exact Or.inr Leaves.Data.blocked382

private theorem pair5469_1_2 (l : Fin 5) :
    allowed (mask5469 1 2) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 1) (pool5469.get 2) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked383
  · exact Or.inr Leaves.Data.blocked384
  · exact Or.inr Leaves.Data.blocked385
  · exact Or.inr Leaves.Data.blocked386
  · exact Or.inr Leaves.Data.blocked387

private theorem pair5469_1_3 (l : Fin 5) :
    allowed (mask5469 1 3) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 1) (pool5469.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked388
  · exact Or.inr Leaves.Data.blocked389
  · exact Or.inr Leaves.Data.blocked390
  · exact Or.inr Leaves.Data.blocked391
  · exact Or.inr Leaves.Data.blocked392

private theorem pair5469_1_4 (l : Fin 5) :
    allowed (mask5469 1 4) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 1) (pool5469.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked393
  · exact Or.inr Leaves.Data.blocked394
  · exact Or.inr Leaves.Data.blocked395
  · exact Or.inr Leaves.Data.blocked396
  · exact Or.inr Leaves.Data.blocked397

private theorem pair5469_1_5 (l : Fin 5) :
    allowed (mask5469 1 5) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 1) (pool5469.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked398
  · exact Or.inr Leaves.Data.blocked399
  · exact Or.inr Leaves.Data.blocked400
  · exact Or.inr Leaves.Data.blocked401
  · exact Or.inr Leaves.Data.blocked402

private theorem pair5469_2_3 (l : Fin 5) :
    allowed (mask5469 2 3) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 2) (pool5469.get 3) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked403
  · exact Or.inr Leaves.Data.blocked404
  · exact Or.inr Leaves.Data.blocked405
  · exact Or.inr Leaves.Data.blocked406
  · exact Or.inr Leaves.Data.blocked407

private theorem pair5469_2_4 (l : Fin 5) :
    allowed (mask5469 2 4) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 2) (pool5469.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked408
  · exact Or.inr Leaves.Data.blocked409
  · exact Or.inr Leaves.Data.blocked410
  · exact Or.inr Leaves.Data.blocked411
  · exact Or.inr Leaves.Data.blocked412

private theorem pair5469_2_5 (l : Fin 5) :
    allowed (mask5469 2 5) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 2) (pool5469.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked413
  · exact Or.inr Leaves.Data.blocked414
  · exact Or.inr Leaves.Data.blocked415
  · exact Or.inr Leaves.Data.blocked416
  · exact Or.inr Leaves.Data.blocked417

private theorem pair5469_3_4 (l : Fin 5) :
    allowed (mask5469 3 4) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 3) (pool5469.get 4) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked418
  · exact Or.inr Leaves.Data.blocked419
  · exact Or.inr Leaves.Data.blocked420
  · exact Or.inr Leaves.Data.blocked421
  · exact Or.inr Leaves.Data.blocked422

private theorem pair5469_3_5 (l : Fin 5) :
    allowed (mask5469 3 5) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 3) (pool5469.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked423
  · exact Or.inr Leaves.Data.blocked424
  · exact Or.inr Leaves.Data.blocked425
  · exact Or.inr Leaves.Data.blocked426
  · exact Or.inr Leaves.Data.blocked427

private theorem pair5469_4_5 (l : Fin 5) :
    allowed (mask5469 4 5) l=true ∨ Blocked 6 (pair word5469 (pool5469.get 4) (pool5469.get 5) l) := by
  fin_cases l
  · exact Or.inr Leaves.Data.blocked428
  · exact Or.inr Leaves.Data.blocked429
  · exact Or.inr Leaves.Data.blocked430
  · exact Or.inr Leaves.Data.blocked431
  · exact Or.inr Leaves.Data.blocked432

private theorem pairRule5469 (i j : Fin pool5469.length) (lt : i<j) (l : Fin 5) :
    allowed (mask5469 i j) l=true ∨ Blocked 6 (pair word5469 (pool5469.get i) (pool5469.get j) l) := by
  fin_cases i <;> fin_cases j <;>
    first | omega
          | exact pair5469_0_1 l
          | exact pair5469_0_2 l
          | exact pair5469_0_3 l
          | exact pair5469_0_4 l
          | exact pair5469_0_5 l
          | exact pair5469_1_2 l
          | exact pair5469_1_3 l
          | exact pair5469_1_4 l
          | exact pair5469_1_5 l
          | exact pair5469_2_3 l
          | exact pair5469_2_4 l
          | exact pair5469_2_5 l
          | exact pair5469_3_4 l
          | exact pair5469_3_5 l
          | exact pair5469_4_5 l

private theorem terminals5469 :
    ∀ i j k : Fin pool5469.length,i<j → j<k → ∀ u v z : Fin 5,
      allowed (mask5469 i j) u=true → allowed (mask5469 i k) v=true → allowed (mask5469 j k) z=true →
      impossibleNine (triple word5469 (pool5469.get i) (pool5469.get j) (pool5469.get k) u v z)=true := by
  decide +kernel
#print axioms terminals5469

theorem maximum_excluded_5469 : GlobalRootExcluded 6 (word 6 ⟨5469,by decide⟩) := by
  have same : word 6 ⟨5469,by decide⟩=word5469 := by decide +kernel
  rw [same]
  apply six_join pool5469 accepted5469 mask5469 ?_ (by decide +kernel) recognize_5469 singles5469
    pairRule5469 terminals5469
  intro d physical
  obtain ⟨j,lo,hi,e⟩ := Erdos132.DenseSixRetained.physical d physical
  exact ⟨j,Or.inl ⟨rfl,lo,hi⟩,e⟩

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.maximum_excluded_5469
