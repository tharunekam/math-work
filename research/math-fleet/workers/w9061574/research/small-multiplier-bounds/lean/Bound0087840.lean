import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0087840 (j : Fin 96) (h : (87840+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(87840+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 87840 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3162277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87846 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4216657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87850 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 702809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87852 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 527143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87862 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87864 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1054381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1054429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87870 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3163357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 527251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87876 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1406033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87880 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1581859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87882 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1054597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87886 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3163933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87888 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9492013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1054717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87894 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3164221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87898 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 703193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 527407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87906 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2109769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87910 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9494389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87912 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87916 6) h)
  · exact ⟨4,4,(by norm_num1 : Nat.Prime 113940433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87918 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9495253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87922 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1055077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87924 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3165301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87930 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1406897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87934 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3165661)⟩
end Erdos203Work.SmallBound
