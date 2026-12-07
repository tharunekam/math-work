import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064608 (j : Fin 96) (h : (64608+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64608+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 258437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 387679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64614 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1033841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64618 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1163143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 387727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64624 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1163251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 387763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 387799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64636 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1163467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 775669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64642 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64644 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 258581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64648 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1551577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64650 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1163719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64654 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 517241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64656 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1034513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 387967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64662 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2327869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64666 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 517337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64668 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 258677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64678 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1552297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 776173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64686 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1034993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64690 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1164439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64698 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 776389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64702 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4658617)⟩
end Erdos203Work.SmallBound
