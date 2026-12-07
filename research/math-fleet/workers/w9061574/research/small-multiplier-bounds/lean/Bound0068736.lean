import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0068736 (j : Fin 96) (h : (68736+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(68736+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 68736 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1099793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 274973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68746 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 549977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68748 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 44549353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68754 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11138311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68778 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1238023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68782 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 825421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68788 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1650937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68790 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4952953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68796 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 52836097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68802 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 825637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 550457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 825709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68812 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1651513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68814 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68818 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68820 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3303409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68824 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1651801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68826 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 275309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 412987)⟩
end Erdos203Work.SmallBound
