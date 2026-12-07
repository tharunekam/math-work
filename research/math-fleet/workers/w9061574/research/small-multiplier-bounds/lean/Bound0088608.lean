import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088608 (j : Fin 96) (h : (88608+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88608+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88608 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2126617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88612 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3190069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 354461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88620 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1063453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88624 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1063501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1595287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88630 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 11344769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 354533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 531823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88638 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9573013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88642 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6382297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88644 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 354581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88648 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12765457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1063813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88654 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2127721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88656 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1418513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88662 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4787803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88666 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 709337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88668 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 354677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 354701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88678 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 709433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88680 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 68107009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88684 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3192661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88686 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1596367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 532159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 532183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88698 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4789747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88702 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2128873)⟩
end Erdos203Work.SmallBound
