import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0044160 (j : Fin 96) (h : (44160+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(44160+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 44160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 529933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 795079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44172 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1590229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44176 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 795187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44178 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7156999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 530197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44184 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44188 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44190 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 530293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44194 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1414241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44202 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 707249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44206 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 353657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 795763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44212 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44214 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 795871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44218 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 795943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 530653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44224 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 530701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44226 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 707633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44230 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44238 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 530869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44248 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44250 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 708017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44254 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 354041)⟩
end Erdos203Work.SmallBound
