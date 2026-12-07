import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0044736 (j : Fin 96) (h : (44736+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(44736+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 44736 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 805267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44740 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 805339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44746 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 357977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 536989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 268519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44754 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44760 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 537133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44764 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 537181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44766 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 805807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44770 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4835269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44772 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2417743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44776 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1074649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44778 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 806023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44782 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44784 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2149681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44788 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 358313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 268747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 268783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44800 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44802 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 268843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 537709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44818 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5736833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 268927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44824 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 358601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44826 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4303393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44830 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1434593)⟩
end Erdos203Work.SmallBound
