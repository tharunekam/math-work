import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014976 (j : Fin 96) (h : (14976+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14976+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14976 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 239633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14980 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 119849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14998 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 119993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15012 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 240209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 270307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15018 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15024 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15036 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15042 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 361033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15046 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 541693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15048 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 722353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15052 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 481697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15054 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 240881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15058 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15060 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 542197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15064 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 361561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15070 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 120569)⟩
end Erdos203Work.SmallBound
