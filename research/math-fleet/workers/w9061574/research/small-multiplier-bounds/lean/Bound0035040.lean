import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0035040 (j : Fin 96) (h : (35040+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(35040+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 35040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35044 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 841081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35050 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 280409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35056 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 841369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 420757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35068 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35070 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 420853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35074 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 841801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35076 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 631387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35088 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2526409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35092 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2526697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35098 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35100 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 631819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35112 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35116 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1264213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35124 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 421501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35128 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 281033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35130 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 7588297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70271)⟩
end Erdos203Work.SmallBound
