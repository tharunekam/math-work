import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0094752 (j : Fin 96) (h : (94752+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(94752+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 94752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 379013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94756 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 27290017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1137109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94762 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3032417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94764 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2274361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1137229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 568627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94774 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 758201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94776 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1516433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94780 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3032993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 379133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 568723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94788 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 379157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94792 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6825097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94794 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1706311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94798 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 568807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 568831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94806 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1706527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1137733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94812 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2275513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 568903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 379277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94822 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 18206017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94824 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4551601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94828 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 758633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 568987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94836 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1517393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94842 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1138117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569083)⟩
end Erdos203Work.SmallBound
