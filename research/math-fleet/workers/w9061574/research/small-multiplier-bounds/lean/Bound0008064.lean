import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0008064 (j : Fin 96) (h : (8064+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(8064+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 8064 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8068 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8070 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 290557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8074 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 64601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8076 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 96997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8088 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 145603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8092 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8098 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 64793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 97213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8104 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 194521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8106 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8116 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 64937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 97429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8122 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 259937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8124 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8128 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 65033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8134 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 195241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8142 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 97789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8152 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 587017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8158 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16319)⟩
end Erdos203Work.SmallBound
