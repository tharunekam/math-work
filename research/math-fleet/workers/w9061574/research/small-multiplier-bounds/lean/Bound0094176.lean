import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0094176 (j : Fin 96) (h : (94176+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(94176+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 94176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 376709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94180 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1695259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94182 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1506929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94186 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 753497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 376757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1130317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 565171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94198 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4521553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 565207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94204 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1695691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94206 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5087179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94210 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 753689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 376853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 565303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1130629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94222 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1130677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94224 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6784201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 565387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94234 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1696231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 376949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94240 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94242 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1507889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 565483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94248 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6031937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94252 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 565519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 377021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94258 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 565567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94264 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 754121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 565603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1131253)⟩
end Erdos203Work.SmallBound
