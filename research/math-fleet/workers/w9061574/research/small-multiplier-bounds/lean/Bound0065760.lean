import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0065760 (j : Fin 96) (h : (65760+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(65760+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 65760 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 789133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65764 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 526121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65766 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3156817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65772 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1578553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65776 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2367973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65778 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7104133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 394699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65784 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1052561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65788 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3157873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 394747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65796 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1184347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65800 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6316897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65802 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 263213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65806 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1184527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 789709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65814 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1184671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65818 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65820 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2369557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65824 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 526601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 394963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 394987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65832 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1579993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65838 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1185103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65844 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3160561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 790189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131711)⟩
end Erdos203Work.SmallBound
