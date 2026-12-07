import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0089952 (j : Fin 96) (h : (89952+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89952+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 89952 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3238309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 539743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 359837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89962 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6477337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89964 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4858111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89970 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3238957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89974 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 539863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89980 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4319089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 539899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89986 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 19437193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89988 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14578219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89992 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1079917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 359981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90000 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1440017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90004 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4320241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90006 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3240253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90010 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90012 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90016 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2160409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1080229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90024 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1080301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90028 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1620523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1620667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90040 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1620739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90042 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1440689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540283)⟩
end Erdos203Work.SmallBound
