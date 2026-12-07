import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091872 (j : Fin 96) (h : (91872+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91872+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91872 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1469969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91876 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3307573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91878 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4410193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91882 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3307789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91888 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 735113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 551347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91894 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1654111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91896 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 26466337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 551407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91902 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 551443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91908 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91912 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13235473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91914 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1470641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91918 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1103029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91920 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1654579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91924 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1103101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91926 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2206249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 551587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91936 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4412977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91938 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1654903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 551659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91948 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4413553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91950 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 44688187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 551731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 551743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 551767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91966 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 52972993)⟩
end Erdos203Work.SmallBound
