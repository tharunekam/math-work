import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0061248 (j : Fin 96) (h : (61248+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61248+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 61248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61252 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61258 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 735109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61260 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6616189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61264 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 490121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61270 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 490169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61272 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 15685889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61278 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 19854397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61290 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13238857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61296 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2942257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61300 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1961633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61306 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 17656417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61308 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8828497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61314 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 245261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 735829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61320 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 735853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61324 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61326 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2943697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61332 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 735997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61336 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 490697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61338 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1472137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368059)⟩
end Erdos203Work.SmallBound
