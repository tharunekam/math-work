import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026880 (j : Fin 96) (h : (26880+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26880+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26880 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 322573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26884 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2903581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26892 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 430289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26896 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 645529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26898 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 645577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26902 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1937017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26908 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26910 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2583457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26922 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26928 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26934 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26938 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 646537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26940 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 969877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 323413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26952 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 646873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 323581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26970 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 485479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26974 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53951)⟩
end Erdos203Work.SmallBound
