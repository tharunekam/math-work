import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031008 (j : Fin 96) (h : (31008+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31008+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31008 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1488433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31012 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 744313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31014 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1116541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31020 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1489009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31024 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 248201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 124133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31036 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 3972737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 558703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 124181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31050 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 372613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31054 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 248441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 372733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31062 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31066 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 248537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31068 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 124277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31072 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 372877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 124301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31078 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1678267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 372973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31086 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 124349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31090 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 559639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31092 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 746233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31098 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1990337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62207)⟩
end Erdos203Work.SmallBound
