import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019584 (j : Fin 96) (h : (19584+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19584+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19584 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19588 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 235069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19590 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 705277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19596 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 313553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19600 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 352819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 117619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 117643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19612 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19614 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 706141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 117727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19626 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 117787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19632 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 314129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19636 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 942577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19638 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1256897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19642 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1060723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19644 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 353611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 235789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 235813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19654 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 471721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19656 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 314513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19666 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 354007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19668 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 354043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19672 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 236077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 118051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39359)⟩
end Erdos203Work.SmallBound
