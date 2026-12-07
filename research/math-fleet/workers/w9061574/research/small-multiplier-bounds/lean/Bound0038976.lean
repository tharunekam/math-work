import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038976 (j : Fin 96) (h : (38976+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38976+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38976 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 623633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38980 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 467773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38982 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 623729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 233923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 467869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38992 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1247777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38994 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 467941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39004 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1404181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 468157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39018 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2497217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39024 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 624401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39036 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 624593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39040 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 468493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 702847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39048 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2108647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 468709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39060 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 624977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39064 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 468781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 156269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39070 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1250273)⟩
end Erdos203Work.SmallBound
