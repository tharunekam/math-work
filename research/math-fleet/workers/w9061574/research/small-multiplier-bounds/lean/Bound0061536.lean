import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0061536 (j : Fin 96) (h : (61536+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61536+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 61536 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 984593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 246173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 369283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 738589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61552 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 369319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 369331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61558 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1969889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61560 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2216197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61564 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 738781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1108207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61570 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61572 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 738877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61576 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 492617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 246317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61582 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2216989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 739021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61588 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 739069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61590 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2217277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61596 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1108747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61602 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8870833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61606 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8871409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61608 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3326887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61612 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13308409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61614 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 11830081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61620 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 985937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 369751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61626 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 246509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61630 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 493049)⟩
end Erdos203Work.SmallBound
