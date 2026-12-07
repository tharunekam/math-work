import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0063072 (j : Fin 96) (h : (63072+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(63072+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 63072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 252293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 378463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63078 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3027793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63082 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 27251857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63084 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 252341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63088 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6813613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63090 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1009457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 378571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 378583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63100 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1135819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 378619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63106 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 504857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63108 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1135963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63112 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 378691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63118 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 504953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63120 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1009937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63124 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2020001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 252509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63130 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 505049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 252533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 378823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63138 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3030673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63142 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6061729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63144 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6061921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63148 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 8083073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63150 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1136719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63156 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3031537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63162 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4042433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63166 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1137007)⟩
end Erdos203Work.SmallBound
