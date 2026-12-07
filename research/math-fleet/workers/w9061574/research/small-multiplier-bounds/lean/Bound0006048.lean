import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0006048 (j : Fin 96) (h : (6048+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6048+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 6048 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6054 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 72661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6058 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 72733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6064 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 109171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6066 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 97073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6070 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6072 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 97169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6076 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 109387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 72997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6084 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 292081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6088 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 438409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6090 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 109639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6108 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 73309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6112 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6120 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 73453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6136 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 147289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 110503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6142 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 884593)⟩
end Erdos203Work.SmallBound
