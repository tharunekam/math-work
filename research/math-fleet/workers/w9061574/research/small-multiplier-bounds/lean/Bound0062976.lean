import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062976 (j : Fin 96) (h : (62976+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62976+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62976 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1511449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62980 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62982 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1007729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62986 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1511689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 755869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62992 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2015777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62994 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1007921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62998 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1511977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63000 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1008017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 252029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63010 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63012 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1008209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63016 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3024817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63018 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6806053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63024 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 252101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63028 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4538089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 756373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63034 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 756421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 378223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63040 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2017313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 252173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 378283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63048 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1134883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63054 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1513321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63058 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 504473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63060 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3026929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63064 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63066 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1513609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63070 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126143)⟩
end Erdos203Work.SmallBound
