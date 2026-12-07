import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0030048 (j : Fin 96) (h : (30048+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30048+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 30048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 360589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30058 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 240473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30060 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1082197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30066 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 481073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30070 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 360853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 120293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30078 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 360949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30082 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 361069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30094 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 541711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30096 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1444657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 361213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 120413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 541927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30108 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2167849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30114 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 542071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30118 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 240953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30120 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1084357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30126 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 482033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30130 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 241049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 542467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30138 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 120557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30142 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 964577)⟩
end Erdos203Work.SmallBound
