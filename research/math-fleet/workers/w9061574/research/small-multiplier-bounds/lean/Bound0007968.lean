import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007968 (j : Fin 96) (h : (7968+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7968+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7968 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 95629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7972 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 191353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7974 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 95701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7978 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7980 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 95773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7986 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 191689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7992 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 31973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7996 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 63977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7998 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 95989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8002 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8004 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 192121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8008 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 144163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8010 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 769057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8016 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8020 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 144379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8022 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 192553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8038 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 96469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8044 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8050 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8056 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 773473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16127)⟩
end Erdos203Work.SmallBound
