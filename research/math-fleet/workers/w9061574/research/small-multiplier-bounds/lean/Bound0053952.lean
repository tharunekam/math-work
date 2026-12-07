import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0053952 (j : Fin 96) (h : (53952+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(53952+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 53952 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1942309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53956 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 431657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 647509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53964 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 971371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53968 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7771537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53970 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 863537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53974 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 215909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53980 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1727393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 323899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 323923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53988 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1295737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53992 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 647917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 215981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54000 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5832109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54006 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7777009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54010 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54012 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1944469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54016 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 432137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 648229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54022 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1728737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 324151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54028 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2917567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54030 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 8753023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 324211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54036 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 216149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54040 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5187937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 216173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 972847)⟩
end Erdos203Work.SmallBound
