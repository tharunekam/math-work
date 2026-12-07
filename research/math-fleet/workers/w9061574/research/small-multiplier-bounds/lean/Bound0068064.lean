import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0068064 (j : Fin 96) (h : (68064+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(68064+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 68064 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1633561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68068 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 408427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68074 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 544601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68076 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3267697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68086 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1634089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68088 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1225603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68092 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1634233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68098 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 544793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 408607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 408631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 408643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68112 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 408703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68122 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68124 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3678751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68128 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 545033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 408787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68134 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1635241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68140 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1226539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68142 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2453149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68146 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2453293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68148 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1226683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 817837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68158 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136319)⟩
end Erdos203Work.SmallBound
