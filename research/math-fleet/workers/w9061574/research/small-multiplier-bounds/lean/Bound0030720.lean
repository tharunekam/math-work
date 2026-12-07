import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0030720 (j : Fin 96) (h : (30720+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30720+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 30720 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 368653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 184351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30726 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 491633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30732 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 737593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30736 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 245897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30738 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30744 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 553411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30748 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1475953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 369013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30754 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30756 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 492113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 184567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30762 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 738313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30766 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1476817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 123077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 184651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 184687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 184711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 554167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30792 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 7883009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30796 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 554347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 554383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30802 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 369637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 184831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30808 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 246473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30810 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1109197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61631)⟩
end Erdos203Work.SmallBound
