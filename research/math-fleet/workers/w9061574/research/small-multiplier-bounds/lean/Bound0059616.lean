import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0059616 (j : Fin 96) (h : (59616+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(59616+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 59616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 357703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 357739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59626 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 477017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 715549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 715621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59638 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1431337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59640 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 954257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59644 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 357883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59650 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 477209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59652 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5726689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59656 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1431769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 715909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59662 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1909217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59664 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 954641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59668 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1909409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59670 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1074079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59682 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 954929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59686 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 477497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59688 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3820097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59698 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 477593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 716413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59704 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1074691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59706 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59710 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5732257)⟩
end Erdos203Work.SmallBound
