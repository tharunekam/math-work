import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0034560 (j : Fin 96) (h : (34560+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(34560+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 34560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34564 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 829561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34566 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 553073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34570 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34572 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1244629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 414949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34582 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 829993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34588 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 415069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34608 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 830617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34620 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 7478137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34624 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1108001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34636 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 277097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 415669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 415717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34644 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34648 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 623683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34650 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 554417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207931)⟩
end Erdos203Work.SmallBound
