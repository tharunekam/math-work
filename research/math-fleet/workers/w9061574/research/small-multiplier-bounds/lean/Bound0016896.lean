import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016896 (j : Fin 96) (h : (16896+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16896+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16900 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 135209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 101419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16906 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 135257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16908 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 304363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16914 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 202981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16918 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 135353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 101527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16926 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16936 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 135497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16938 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16942 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 203317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16944 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 203341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16948 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 135593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16950 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 271217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16960 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16966 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 305407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16968 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 407257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 101839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16978 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 4889953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16980 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 203773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16984 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 203821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16986 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1834597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16990 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 135929)⟩
end Erdos203Work.SmallBound
