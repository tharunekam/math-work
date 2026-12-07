import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0027456 (j : Fin 96) (h : (27456+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27456+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 27456 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 109829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 329557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 494407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 329629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27474 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 439601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 329773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 164911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27486 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 659689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27490 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27492 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 989749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27496 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 219977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27498 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1484947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27502 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 330037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27504 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 330061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27508 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 660217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27510 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 330133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27514 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1320721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 110069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27520 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 220169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27522 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 5284417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27526 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 220217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27528 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1761857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27532 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 881057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27544 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 220361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27546 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 440753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55103)⟩
end Erdos203Work.SmallBound
