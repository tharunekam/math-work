import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0089088 (j : Fin 96) (h : (89088+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89088+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 89088 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2138137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89092 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 534571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89098 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2138377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 534607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 534631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89106 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2138569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89112 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89116 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3208213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1069429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89122 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89124 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89130 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1069573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 534811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89140 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 713129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89142 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1426289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 534883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89148 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9628093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89152 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2139817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1069933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89164 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4814911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89166 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1426673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89170 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8560417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89176 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 713417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89178 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1070149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 535099)⟩
end Erdos203Work.SmallBound
