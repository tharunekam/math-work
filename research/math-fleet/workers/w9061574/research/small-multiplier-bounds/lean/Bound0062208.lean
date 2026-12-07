import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062208 (j : Fin 96) (h : (62208+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62208+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 746509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62212 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62214 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62218 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1493257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62224 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 497801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 746773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62232 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 746797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62236 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2240533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62238 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 746869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62248 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 497993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62250 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1120519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62254 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1120591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62256 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1120627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62262 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 747157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62266 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1120807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62268 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3985217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62272 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 747277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62274 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2241901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62278 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1121023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62280 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13452697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62284 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 747421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62286 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3363499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 747493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62292 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 996689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62298 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1121383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62302 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1993697)⟩
end Erdos203Work.SmallBound
