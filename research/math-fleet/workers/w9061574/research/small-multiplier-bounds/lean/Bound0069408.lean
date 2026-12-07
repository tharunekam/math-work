import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069408 (j : Fin 96) (h : (69408+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69408+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 277637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 832957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69414 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69418 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7497253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69420 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6664417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69424 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 833101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69426 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2499373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69430 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69432 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 833197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 277757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69444 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3750031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69450 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5000473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69454 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 833461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69456 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 277829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 833557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1250407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69468 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1250443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69484 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 833821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69486 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1111793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1667833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69496 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3752839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69498 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1250983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417019)⟩
end Erdos203Work.SmallBound
