import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074592 (j : Fin 96) (h : (74592+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74592+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 298373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74596 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3580657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 895189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74602 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 12085687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74604 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1790521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 895309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 895333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74614 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1343071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 447703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74620 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2387873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74622 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7163809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74626 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2686573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74628 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3582193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74632 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1791193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74634 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1194161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 895669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74640 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3582769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74644 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2388641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 298589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 447907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74652 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1194449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 447943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74658 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1343863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 895957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 447991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74668 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 597353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 448027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74674 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 298709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74680 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3584689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 298733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74686 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 597497)⟩
end Erdos203Work.SmallBound
