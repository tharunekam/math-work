import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000096 (j : Fin 96) (h : (96+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 108 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 112 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 132 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 138 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 144 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 148 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 1193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 156 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 3769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 162 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 166 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 8017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 174 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 178 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 184 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 1481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 1123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 383)⟩
end Erdos203Work.SmallBound
