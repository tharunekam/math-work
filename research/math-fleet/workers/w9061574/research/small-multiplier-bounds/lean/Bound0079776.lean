import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079776 (j : Fin 96) (h : (79776+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79776+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79776 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1276433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79786 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1914889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1436203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79792 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4308823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79794 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1276721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79798 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8618293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79800 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1276817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79816 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1915609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79818 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4310227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 957877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79824 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2873701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79828 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 638633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79830 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3831889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 479023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79840 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79842 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7664929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79846 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3832657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79848 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1437283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 479131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79858 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1916617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 958333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 479191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79866 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79870 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2555873)⟩
end Erdos203Work.SmallBound
