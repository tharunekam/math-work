import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055968 (j : Fin 96) (h : (55968+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55968+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55968 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1343257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55972 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3022543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55974 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 671701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55978 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55980 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2015317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55984 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1007731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1007767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 671893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55992 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 671917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55996 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2687857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55998 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2687953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56002 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1344073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 336031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56010 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1008199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56016 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 224069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56020 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 448169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56022 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 896369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 336163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56028 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 672349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 336211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56038 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 448313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 336247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56044 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2017621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56046 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1345129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56050 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56052 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1345273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56056 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6054157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56058 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3027187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 672757)⟩
end Erdos203Work.SmallBound
