import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098976 (j : Fin 96) (h : (98976+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98976+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98980 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 593899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98986 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 791897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98988 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1781803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98992 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2375833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98994 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1187941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98998 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 791993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99000 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1584017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99004 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 792041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99010 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1782199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99012 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 57031489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99018 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2376457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99028 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4753393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99030 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1782559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1782667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99040 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99048 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1188637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99054 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1188661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99058 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3169889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99064 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 792521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594427)⟩
end Erdos203Work.SmallBound
