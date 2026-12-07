import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026976 (j : Fin 96) (h : (26976+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26976+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26976 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 485587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26980 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 863393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26982 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 323797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26988 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1295473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26992 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26998 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1295953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 162007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27006 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2592673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27010 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 5834377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27012 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 162079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 486307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27018 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1459027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27022 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 864737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27024 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 324301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27030 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 486559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27034 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 648841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 486667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27040 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27042 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 324517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27046 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2596513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 324589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 324637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27054 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 324661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27058 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 865889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 324733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 162391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27066 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 433073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27070 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 216569)⟩
end Erdos203Work.SmallBound
