import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012000 (j : Fin 96) (h : (12000+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12000+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12000 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 144013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12010 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12012 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 288313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12018 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1298053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12024 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 216451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12028 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 96233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12030 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 192497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12040 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12042 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 289033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12046 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 96377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12048 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12054 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 144709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12064 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 1954531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12066 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 193073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12070 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 579409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12072 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 651943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12076 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 217387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12078 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 289897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12082 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 434989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12084 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12094 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 580561)⟩
end Erdos203Work.SmallBound
