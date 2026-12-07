import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055776 (j : Fin 96) (h : (55776+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55776+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55776 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 892433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55780 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5354977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1004167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55788 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6025213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 334759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 334771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55798 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55800 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 892817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55806 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55812 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55816 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3014119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55822 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 12057769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55824 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 669901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55828 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 334987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55834 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1340041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55836 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5360353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 335047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55842 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 893489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55846 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1340329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55848 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2680753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 670237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 335131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55858 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1340617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 670333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55864 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55866 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55870 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 446969)⟩
end Erdos203Work.SmallBound
