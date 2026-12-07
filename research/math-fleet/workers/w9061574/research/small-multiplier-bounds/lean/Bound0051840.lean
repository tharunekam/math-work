import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0051840 (j : Fin 96) (h : (51840+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(51840+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 51840 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 829457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51844 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1659041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51846 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 25197643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51852 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3733417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51856 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 414857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51858 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 933463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1244713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51864 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 829841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51868 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 933643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51870 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4979617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51874 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1245001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51876 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51880 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1867717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 311299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 311323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 622669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 311371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51898 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 14946913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 311407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51910 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 934399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51912 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51916 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2803519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51918 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 934543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 311539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 311551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51928 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 934723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51930 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5608549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51934 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 623221)⟩
end Erdos203Work.SmallBound
