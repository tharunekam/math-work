import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0015648 (j : Fin 96) (h : (15648+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15648+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 15648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 62597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15654 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 187861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15658 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15664 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 281971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15666 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 250673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15670 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1128313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15672 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 376153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15678 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 376297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15690 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 251057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15696 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 376729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15706 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 376969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15708 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1131049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15712 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1508449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15714 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 62861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15718 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 125753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15726 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 566173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15730 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 283159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15736 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 125897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 188869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15742 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 503777)⟩
end Erdos203Work.SmallBound
