import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0035616 (j : Fin 96) (h : (35616+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(35616+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 35616 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 142469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35622 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 427477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 641287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35628 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1710193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 427621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35638 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 285113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35644 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 285161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 142589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 427813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35652 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35658 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 641863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35664 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1283941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35670 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 570737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 142733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35686 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 285497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35688 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 142757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35694 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1285021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35700 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1285237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35704 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35710 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 642799)⟩
end Erdos203Work.SmallBound
