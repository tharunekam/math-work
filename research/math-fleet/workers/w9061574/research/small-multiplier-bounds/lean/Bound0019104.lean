import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019104 (j : Fin 96) (h : (19104+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19104+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19104 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 76421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19108 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19110 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 9287947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19116 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 305873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19120 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 611873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 76493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19126 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 688573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19128 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 229549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 114799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 76541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19138 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 153113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 114847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19144 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 344611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 114883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19150 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 229837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19156 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1034479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19158 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 344863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 229981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19168 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 153353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19170 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 920209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19176 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 920497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19180 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 153449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19182 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 76733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 115123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 76757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19192 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 460633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19194 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 76781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 230389)⟩
end Erdos203Work.SmallBound
