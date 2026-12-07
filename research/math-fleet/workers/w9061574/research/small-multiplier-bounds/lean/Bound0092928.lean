import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0092928 (j : Fin 96) (h : (92928+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92928+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 92928 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4460593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92932 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2973857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 557611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1115269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92940 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1672939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 557671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92946 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5019139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92952 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2230873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 557743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92962 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 557779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1115581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92968 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2975009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92970 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4462609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92974 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 557863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92980 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 743849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 557899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92986 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4463377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92992 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92998 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1673983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 558007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93004 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 20089081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93006 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4464337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93010 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93012 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1488209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93016 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 744137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1116229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 558139)⟩
end Erdos203Work.SmallBound
