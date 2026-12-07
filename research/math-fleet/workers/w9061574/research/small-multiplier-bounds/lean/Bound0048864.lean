import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048864 (j : Fin 96) (h : (48864+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48864+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48864 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7916131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48868 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 390953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48870 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 879679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48874 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 586501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 293263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48880 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 391049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48882 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 782129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48886 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 15839389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48888 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3520009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48898 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2347153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 586813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 293431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48906 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4695073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 293467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48912 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7043473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48916 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 391337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48924 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 587101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 587173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48936 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 782993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 293659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48946 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5286277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48948 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2643247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 587437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48954 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 881191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97919)⟩
end Erdos203Work.SmallBound
