import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0095136 (j : Fin 96) (h : (95136+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95136+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 95136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1712467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95140 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 570859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95146 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 761177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95148 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4567153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 570919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 380621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1141909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 570967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95164 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95166 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1713007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95170 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4568209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95172 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1522769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95176 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 761417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95178 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1713223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95182 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95184 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1142269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95194 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95196 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1523153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95202 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2284873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95206 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5141179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95208 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 380837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95214 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1523441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95218 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6855769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95220 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1713979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95224 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2285401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 380909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1142773)⟩
end Erdos203Work.SmallBound
