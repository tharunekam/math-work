import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0099072 (j : Fin 96) (h : (99072+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(99072+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 99072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99076 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1783387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99078 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1783423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1189093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99096 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4756657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1189213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99106 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2378569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99114 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3568141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99118 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4757713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99120 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1189453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99130 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3172193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99138 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4758673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1189717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99144 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1189789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99150 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1784719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 594931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99156 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 396629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99162 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3569869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595003)⟩
end Erdos203Work.SmallBound
