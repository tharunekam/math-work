import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0032832 (j : Fin 96) (h : (32832+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(32832+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 32832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 393997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 131357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32844 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 131381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32850 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 591319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32854 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 591391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32856 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 525713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32860 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 591499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32862 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 394357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32868 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 131477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32872 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 10650853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32874 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 131501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 394549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32880 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1578289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32886 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 526193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32898 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 789577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32904 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 394861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32908 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 263273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32910 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1184797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32916 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 592507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32920 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32926 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1778059)⟩
end Erdos203Work.SmallBound
