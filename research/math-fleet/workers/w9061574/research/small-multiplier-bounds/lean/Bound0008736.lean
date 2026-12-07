import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0008736 (j : Fin 96) (h : (8736+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(8736+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 8736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8742 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 104917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8746 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 209929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8748 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 157483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8752 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 105037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8754 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 315181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8764 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 70121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 35069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8776 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 947917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8778 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 35117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 105397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8784 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 35141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8788 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 105541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8802 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1267633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 70457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8808 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 158563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8814 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 141041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 105829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8820 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 317557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8830 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 158959)⟩
end Erdos203Work.SmallBound
