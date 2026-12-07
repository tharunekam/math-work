import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024000 (j : Fin 96) (h : (24000+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24000+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24000 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 384017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24006 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 384113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24010 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24012 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24018 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 432343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24024 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 864901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24028 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 192233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24030 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 384497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24034 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 432631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24036 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24046 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 192377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24048 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 577177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24052 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1298863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24054 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24058 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 288733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24064 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24076 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 192617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24078 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 577897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 288997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 144511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24090 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 433639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 289141)⟩
end Erdos203Work.SmallBound
