import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0059040 (j : Fin 96) (h : (59040+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(59040+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 59040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1062847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59052 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4251817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59056 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 472457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59058 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1417417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59064 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1063243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59070 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2835409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59086 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 472697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59088 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9572419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 709117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59098 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 472793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59100 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2836849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59106 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59112 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 945809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59122 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59124 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 354751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59130 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1064359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59134 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1064431)⟩
end Erdos203Work.SmallBound
