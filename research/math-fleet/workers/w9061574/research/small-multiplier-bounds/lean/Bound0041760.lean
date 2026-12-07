import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0041760 (j : Fin 96) (h : (41760+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(41760+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 41760 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 501133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41764 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1002361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41766 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 668273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41770 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 751879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41772 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1002553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41776 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 751987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41778 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 167117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41782 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1337057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41784 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2005681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41788 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41790 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 501493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41796 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1504693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 250807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41802 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 167213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41806 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 752527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41808 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1003417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41812 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3010537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 167261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41818 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41820 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4014817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 250951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41826 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 167309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41830 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 501997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41836 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1004089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41838 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1004137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41844 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 167381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41848 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 334793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41850 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4017697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41854 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 502261)⟩
end Erdos203Work.SmallBound
