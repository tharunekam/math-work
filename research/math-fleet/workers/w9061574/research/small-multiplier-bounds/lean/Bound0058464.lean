import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0058464 (j : Fin 96) (h : (58464+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58464+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 58464 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 701629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 701653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 350851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58476 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 14970113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 350887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 350899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58486 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 467897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1052803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1403833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 350971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58498 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4211929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58500 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5616097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58506 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58516 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 468137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58518 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4213369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58522 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2106829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 702349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58530 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2107117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58534 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58540 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1053739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 351259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58546 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2810257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58552 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2107909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58554 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1053991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117119)⟩
end Erdos203Work.SmallBound
