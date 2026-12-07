import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0008832 (j : Fin 96) (h : (8832+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(8832+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 8832 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8836 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 2545057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8838 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 424273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8842 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 282977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8844 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 35381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8848 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 70793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8850 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 106213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8854 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 70841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8856 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 850273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8860 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 159499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8862 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 106357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8866 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 70937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8868 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 425713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8874 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 106501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8878 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 213097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8880 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 142097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8884 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 71081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 53323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8892 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 35573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8896 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 320293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 35597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8904 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 106861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8908 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 481087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8910 6) h)
  · exact ⟨4,4,(by norm_num1 : Nat.Prime 11548657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8914 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 285281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 53503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 53527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8922 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 107077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8926 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 160687)⟩
end Erdos203Work.SmallBound
