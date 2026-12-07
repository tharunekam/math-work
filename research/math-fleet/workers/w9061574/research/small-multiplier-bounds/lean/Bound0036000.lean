import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036000 (j : Fin 96) (h : (36000+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36000+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36000 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 648019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36004 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 864121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36006 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 864169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36010 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 288089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36012 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 13828993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 216103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36018 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 648343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36024 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 432301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36028 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 432349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 432373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 216211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36036 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1297333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36040 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1297477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 144173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36046 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1297693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 432589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 216319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36054 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 432661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36058 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 649063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36060 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 576977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36064 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 432781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36066 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 865609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36070 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 649279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36072 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 577169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36076 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3896317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36078 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 649423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36082 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36084 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 144341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36088 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1154849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 433093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 216571)⟩
end Erdos203Work.SmallBound
