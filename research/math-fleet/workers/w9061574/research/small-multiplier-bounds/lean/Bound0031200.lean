import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031200 (j : Fin 96) (h : (31200+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31200+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31200 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 6739417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31204 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 374461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31206 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1685179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 124853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31218 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 561943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31224 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 374701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31234 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 249881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31240 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31242 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1124749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31246 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1499857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31248 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 374989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31258 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 250073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31260 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 500177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31264 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1688311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31266 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1500817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31270 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 250169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31272 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31276 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 562987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31288 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1501873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31290 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2252953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62591)⟩
end Erdos203Work.SmallBound
