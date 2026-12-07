import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0015744 (j : Fin 96) (h : (15744+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15744+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 15744 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 62981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15748 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 503969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15750 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 252017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15754 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 63029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15760 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 504353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15762 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 252209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 189229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15778 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 126233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 189421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 63149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15792 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 189517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15796 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1516513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 63197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15804 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 189661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15808 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 126473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 189733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15814 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1138681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 94903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 189877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15826 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 379849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 63317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15834 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 253361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15838 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 126713)⟩
end Erdos203Work.SmallBound
