import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0077952 (j : Fin 96) (h : (77952+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(77952+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 77952 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4209463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 467743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77958 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1871017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77962 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1871113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 935581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77968 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1403443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 467827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77974 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5614201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77976 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1871449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77980 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 12632923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 467899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77986 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4211299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 311957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77992 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5615497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 311981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77998 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8423893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78000 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1248017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 468067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78012 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 468079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78016 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4212919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78018 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 12639079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78022 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1872553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78024 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 468187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78036 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1248593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78040 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 624329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78042 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4214323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78046 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9990017)⟩
end Erdos203Work.SmallBound
