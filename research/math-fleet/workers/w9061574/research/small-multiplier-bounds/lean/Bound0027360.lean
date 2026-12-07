import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0027360 (j : Fin 96) (h : (27360+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27360+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 27360 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 328333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27370 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 218969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27376 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 219017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27382 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27384 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27390 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1314769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 328813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27408 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2960173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27412 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1973737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27418 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 219353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 329053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27426 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 438833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 329269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27442 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 329317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27444 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 658681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27448 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 494083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27454 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 494191)⟩
end Erdos203Work.SmallBound
