import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0071328 (j : Fin 96) (h : (71328+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(71328+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 71328 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 285317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71332 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 855997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71334 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 856021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71338 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2282849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71344 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1284211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71350 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 856213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71352 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 856237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 856309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71362 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5138137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71364 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 856381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71368 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9135233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71376 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6852193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71380 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 571049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 285533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71386 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1284967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 285557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71394 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1142321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 856813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 285629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71410 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 15424777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71412 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1713913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71418 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 857029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 428539)⟩
end Erdos203Work.SmallBound
