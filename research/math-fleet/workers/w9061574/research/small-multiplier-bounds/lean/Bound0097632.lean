import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0097632 (j : Fin 96) (h : (97632+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(97632+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 97632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 585799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97636 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1757467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1171669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97642 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3124577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97644 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1171789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1171813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97654 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97656 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1562513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97660 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3125153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97666 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1758007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1172029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97672 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3125537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97692 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1172317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97696 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3517093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97698 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2344777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 781673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97710 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1172533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97722 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586363)⟩
end Erdos203Work.SmallBound
