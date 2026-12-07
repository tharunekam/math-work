import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009408 (j : Fin 96) (h : (9408+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9408+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9408 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 112909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9414 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 169471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9418 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9424 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 75401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9426 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 150833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9430 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 113173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9436 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1019197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9438 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 453073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9450 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 340237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9454 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 170227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9462 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9466 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 454417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9468 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 227257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9474 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 170551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9480 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 910177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9490 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 303713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9492 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 341749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9498 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9502 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 684217)⟩
end Erdos203Work.SmallBound
