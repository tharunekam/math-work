import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0005088 (j : Fin 96) (h : (5088+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(5088+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 5088 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 61141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5098 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 163169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5100 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 183637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 61357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5122 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5124 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 92251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5130 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 246289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5140 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 164513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5146 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 41177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5148 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 92683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 61837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 61909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 61933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5164 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5166 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 186013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 31063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5182 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 165857)⟩
end Erdos203Work.SmallBound
