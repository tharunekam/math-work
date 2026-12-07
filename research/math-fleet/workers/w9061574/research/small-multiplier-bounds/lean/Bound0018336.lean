import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0018336 (j : Fin 96) (h : (18336+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18336+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 18336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18340 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18348 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 220189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18354 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18358 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 881233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18360 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 220333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18364 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 146921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18366 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 330607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18370 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 330679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18372 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 440953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18376 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 330787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18382 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18390 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 2979343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18394 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18400 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 147209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18406 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 883537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18414 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18418 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 147353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18424 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 147401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18426 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110587)⟩
end Erdos203Work.SmallBound
