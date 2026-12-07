import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0044832 (j : Fin 96) (h : (44832+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(44832+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 44832 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 268999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44842 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 538117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44844 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44848 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 358793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44850 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1614637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44866 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 807607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44868 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 8614849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44872 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1076953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44880 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1615717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44884 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 538621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44892 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 538789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44908 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44910 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 808399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44914 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 9701641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44916 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1078009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 269527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44922 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 179693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44926 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 359417)⟩
end Erdos203Work.SmallBound
