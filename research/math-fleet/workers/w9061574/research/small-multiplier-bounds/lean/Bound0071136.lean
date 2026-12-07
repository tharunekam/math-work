import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0071136 (j : Fin 96) (h : (71136+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(71136+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 71136 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3414577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71140 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 853693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71142 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71146 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1707529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71148 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1707577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 426919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 426931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71158 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 853933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71164 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 569321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71166 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1138673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71170 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 569369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 427039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71176 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 569417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71178 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 854149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71182 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2277857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71184 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71188 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5125609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71190 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1281439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71194 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71196 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1281547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71202 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 427243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71208 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1709017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71212 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71214 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1281871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 854629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 427327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 427351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71226 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3846259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71230 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2279393)⟩
end Erdos203Work.SmallBound
