import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0013632 (j : Fin 96) (h : (13632+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(13632+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 13632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 81799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13636 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 109097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13638 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 327337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13642 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 327433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13644 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13648 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13650 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 218417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 81931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13656 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 81967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13662 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 983737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13668 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 656113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13672 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13678 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 109433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 164173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13684 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 109481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13686 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 218993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13690 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 246439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13698 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 328777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13704 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 109673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13720 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 164653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13726 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 247087)⟩
end Erdos203Work.SmallBound
