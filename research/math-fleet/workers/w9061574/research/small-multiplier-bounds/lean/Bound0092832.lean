import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0092832 (j : Fin 96) (h : (92832+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92832+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 92832 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92836 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 742697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92838 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2228137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 557059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92844 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1671211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92850 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1114213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92856 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1485713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92860 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92866 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5014819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92868 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1671643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92874 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1114501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1114549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92880 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1114573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92884 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3343861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92890 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 743129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92892 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92896 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 743177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92898 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13377457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92902 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1114837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92904 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10033741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92908 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92910 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1486577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92916 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92920 6) h)
  · exact ⟨11,0,(by norm_num1 : Nat.Prime 190302209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92922 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2230153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92926 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 26762977)⟩
end Erdos203Work.SmallBound
