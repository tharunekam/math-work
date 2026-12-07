import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088896 (j : Fin 96) (h : (88896+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88896+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88896 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 19201753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88900 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 711209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88902 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2133673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88906 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4267537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1066909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88912 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 28807813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88914 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1066981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88920 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8536417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88924 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2134201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88926 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1422833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88930 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4268689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88932 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3201589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88936 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 711497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88938 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5692097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 533671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88948 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4803247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88950 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3202237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88954 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2134921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88956 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1601227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88960 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9607789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 355853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88966 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 11387777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88968 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1601443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88972 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8541409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88974 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1067701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88978 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1067749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 533887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88984 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1601731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88986 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2135689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88990 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 711929)⟩
end Erdos203Work.SmallBound
