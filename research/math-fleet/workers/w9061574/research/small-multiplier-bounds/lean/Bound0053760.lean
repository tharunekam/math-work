import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0053760 (j : Fin 96) (h : (53760+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(53760+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 53760 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 967699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53766 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2903419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53772 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 860369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53776 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1290649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53778 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2581393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 645397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53784 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 215141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53788 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1290937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53800 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53802 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2905363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53806 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1291369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53808 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2905687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53812 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 11623609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 215261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53818 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 430553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53820 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1937557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53826 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 215309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53830 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 430649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53832 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53836 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 430697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53838 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 20674177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53844 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 215381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53850 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 861617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 323131)⟩
end Erdos203Work.SmallBound
