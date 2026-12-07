import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036768 (j : Fin 96) (h : (36768+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36768+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 441229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36774 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 661951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 441349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36786 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1986499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36792 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 441517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 147197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36804 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 147221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36808 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5963059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36810 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 588977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36814 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 662671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 220903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 147293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36826 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1325773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36828 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2357057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36832 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3535969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 147341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 221047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 221071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 221083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36850 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 294809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 442237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36856 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1990279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36858 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 663463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36862 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73727)⟩
end Erdos203Work.SmallBound
