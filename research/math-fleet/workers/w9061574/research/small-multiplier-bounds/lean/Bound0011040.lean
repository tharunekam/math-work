import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0011040 (j : Fin 96) (h : (11040+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(11040+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 11040 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 794953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11044 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11050 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 1790263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 132637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 66343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 132709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 132757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11064 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 265561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11068 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 354209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11070 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 398557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11074 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 354401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 66463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11080 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 398917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 66499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 66523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11088 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 133117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11098 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 88793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 133213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11104 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 133261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 66643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11110 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 199999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11112 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11116 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 88937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11118 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 533713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11122 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11124 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11130 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1068577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22271)⟩
end Erdos203Work.SmallBound
