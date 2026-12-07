import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0023040 (j : Fin 96) (h : (23040+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(23040+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 23040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 138247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23044 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23050 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 138319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23056 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 553369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23062 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 553513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23064 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 276781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23068 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 184553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 138427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 138451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23076 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 553849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23080 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 184649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23086 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 415567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23088 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23092 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23098 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 277213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23104 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 277261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23106 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 554569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23110 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 415999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 138679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23116 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 416107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 277429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 138739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23124 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1480001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23128 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 277549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23130 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 416359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46271)⟩
end Erdos203Work.SmallBound
