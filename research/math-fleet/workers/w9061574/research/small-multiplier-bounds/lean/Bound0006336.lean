import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0006336 (j : Fin 96) (h : (6336+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6336+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 6336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6348 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 152377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6354 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 76261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6358 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 50873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6364 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 114571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6370 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6376 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 612193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6378 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 306193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 38299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6384 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6388 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 153337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6390 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 230077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6394 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6400 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 691309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6402 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 76837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 51257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6408 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 115363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6412 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 153913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6414 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 115471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6418 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 77029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6420 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 1040203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6424 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 77101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6426 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 347059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6430 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 51449)⟩
end Erdos203Work.SmallBound
