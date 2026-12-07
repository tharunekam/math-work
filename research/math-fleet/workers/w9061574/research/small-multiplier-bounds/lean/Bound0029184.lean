import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0029184 (j : Fin 96) (h : (29184+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(29184+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 29184 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 116741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29188 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29190 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 350293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29194 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 116789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29202 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 350437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29206 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 525727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29208 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3154573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29212 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29224 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29226 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 467633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29230 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 526159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 116933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29236 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1052533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29238 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 350869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29242 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 935777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 116981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29248 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 233993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29250 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 8424289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29254 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29260 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 234089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29262 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29266 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1580419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 351229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29272 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 936737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29274 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29278 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2108089)⟩
end Erdos203Work.SmallBound
