import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069024 (j : Fin 96) (h : (69024+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69024+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69024 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2484901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69030 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3313489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69036 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3313777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69040 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1242739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 276173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 414283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69048 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4419137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 414331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69058 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 552473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 414367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69064 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1657561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69066 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1657609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69070 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 276293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69076 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1243387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69078 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1657897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69082 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3730483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69084 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2487061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 829093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69096 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 276389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 414607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69102 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 829237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 414643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69108 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1658617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 414679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 276461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138239)⟩
end Erdos203Work.SmallBound
