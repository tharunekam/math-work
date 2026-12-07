import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036096 (j : Fin 96) (h : (36096+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36096+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36096 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 866329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 216607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 144413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36106 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1299853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36108 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 433309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36112 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 144461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 433429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36120 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 433453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36126 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1300573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 216787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36132 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 11707093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36136 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5203729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36138 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 867337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36142 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36144 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1301221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36148 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 289193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 433813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36154 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 289241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36156 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 144629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 216967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36162 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 578609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 217003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 434029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36172 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5208913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36174 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 144701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36178 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 651223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36180 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1736689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36184 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 217111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36186 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 868489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72383)⟩
end Erdos203Work.SmallBound
