import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0034464 (j : Fin 96) (h : (34464+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(34464+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 34464 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 827161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 413629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 206827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34474 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 7446601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34476 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 137909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34482 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 137933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 206923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 137957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 827833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34494 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 620911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34498 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3725893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 414013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34506 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 552113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34510 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1104353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34516 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 276137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34518 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34528 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 828697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34534 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 621631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34536 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 828889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34540 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 621739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34542 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2487097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34546 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 4422017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34552 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 829273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69119)⟩
end Erdos203Work.SmallBound
