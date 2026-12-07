import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0015456 (j : Fin 96) (h : (15456+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15456+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 15456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 278227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15462 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15466 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 123737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15468 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 371257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15472 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 185677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15474 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 247601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15478 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 123833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15480 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 247697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 61949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15490 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15496 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 278947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15498 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1115929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15502 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 186037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15504 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 372121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15510 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 248177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15514 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 124121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15520 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 186253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15526 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 558973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15528 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 279523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 62141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15540 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 248657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15544 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 62189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 93307)⟩
end Erdos203Work.SmallBound
