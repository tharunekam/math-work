import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0092064 (j : Fin 96) (h : (92064+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92064+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 92064 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1104781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92068 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 39773809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92070 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1104853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92074 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4419601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92076 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2209849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92080 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1657459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92082 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2209993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92088 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1657603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92092 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1105141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92098 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1105213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1657927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92110 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 736889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92112 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 368453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92118 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4974427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92122 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13265713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92124 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92136 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4422577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 368597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92152 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4976263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92154 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1105861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2211817)⟩
end Erdos203Work.SmallBound
