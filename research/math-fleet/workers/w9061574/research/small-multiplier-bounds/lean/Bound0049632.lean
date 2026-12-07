import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0049632 (j : Fin 96) (h : (49632+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49632+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 49632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 198533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49636 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2680399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49638 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3176897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 595717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49644 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 595741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49648 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1191577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 297907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 297931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49656 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1191769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 297967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 595957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49666 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 397337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49668 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7152337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 198701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49678 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 397433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 298087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49684 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49686 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 794993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49690 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 596293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 298159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 894547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49698 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2385553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49702 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1789309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 596461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 397673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49710 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1789597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 298303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 298327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 298339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49726 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 895087)⟩
end Erdos203Work.SmallBound
