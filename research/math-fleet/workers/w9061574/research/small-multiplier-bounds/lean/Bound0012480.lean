import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012480 (j : Fin 96) (h : (12480+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12480+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12490 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 99929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12496 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 224947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12498 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 299977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12502 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 300073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 50021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12508 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 225163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12510 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 200177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12514 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 50069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12520 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 100169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 50093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12526 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 300649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12528 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 225523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12532 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 401057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 75211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12538 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 100313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12540 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 200657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12544 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 100361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12546 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 602257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 75307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12552 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 451909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 226027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12558 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 226063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 50261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12568 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 301657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12570 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1357669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12574 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 150901)⟩
end Erdos203Work.SmallBound
