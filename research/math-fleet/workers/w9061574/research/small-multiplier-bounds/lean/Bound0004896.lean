import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004896 (j : Fin 96) (h : (4896+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4896+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4902 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 117673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 58909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4912 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 157217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4926 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4936 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 88867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4938 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 88903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4948 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 89083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4950 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 89119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4954 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 356761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4956 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 89227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4960 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4968 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 59629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4972 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 179029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4978 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 1433953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4980 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 79697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4984 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 159521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4986 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29947)⟩
end Erdos203Work.SmallBound
