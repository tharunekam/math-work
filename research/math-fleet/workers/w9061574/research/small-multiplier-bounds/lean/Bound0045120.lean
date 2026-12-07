import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045120 (j : Fin 96) (h : (45120+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45120+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45120 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 812179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45124 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 361001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 270763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 812467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 541669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 270859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45144 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 722321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45148 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 8668609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45150 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 722417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 270931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45156 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 270967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45162 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1083913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45168 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3252169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45172 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6504913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45174 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45178 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45180 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2168689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45190 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 542293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45196 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 361577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45198 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45208 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1085017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45210 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 542533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45214 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 813871)⟩
end Erdos203Work.SmallBound
