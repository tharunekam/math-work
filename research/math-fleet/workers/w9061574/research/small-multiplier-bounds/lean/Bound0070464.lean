import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0070464 (j : Fin 96) (h : (70464+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70464+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 70464 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1691161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 422827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70474 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1691401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70476 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 18042113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70480 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5074633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70482 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 422923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1268803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70492 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2537749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70494 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 845941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70498 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 845989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70500 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3384049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70504 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 564041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 846229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70522 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3808243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70528 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 564233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70530 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1128497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70534 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 846421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70536 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3808999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 846493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70546 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1269847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 846589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70558 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1270063)⟩
end Erdos203Work.SmallBound
