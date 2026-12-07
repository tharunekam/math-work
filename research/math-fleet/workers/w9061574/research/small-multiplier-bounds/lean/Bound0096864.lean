import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096864 (j : Fin 96) (h : (96864+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96864+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96864 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4649521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96868 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3099809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96876 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 387509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96882 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1162597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1162669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96892 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5232223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96894 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1162741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96898 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96910 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4651729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96912 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1162957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96916 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1744507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 387677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96930 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1550897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96936 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 387749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96942 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1551089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96948 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13960657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96952 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3102497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96958 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13962097)⟩
end Erdos203Work.SmallBound
