import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026592 (j : Fin 96) (h : (26592+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26592+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26596 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 212777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26598 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 319237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 159631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26608 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 212873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 159667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26616 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 958213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26620 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 212969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 159739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 159763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26628 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1437967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26634 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26640 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1278769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 159871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26646 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 426353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26650 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 213209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26652 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 5117377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26656 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2878957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26658 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26664 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26668 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 480043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 320053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26674 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 320101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26676 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 640249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26682 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1440883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26686 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 480367)⟩
end Erdos203Work.SmallBound
