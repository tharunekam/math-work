import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0018720 (j : Fin 96) (h : (18720+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18720+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 18720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18724 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2022301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18736 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 449689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 224869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18744 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 337411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18748 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 149993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18754 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18760 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 150089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 225157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18768 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1013527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18774 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 450601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 225349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18790 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 150329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18796 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 150377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 338383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 225733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18814 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 225781)⟩
end Erdos203Work.SmallBound
