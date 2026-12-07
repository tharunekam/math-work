import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057120 (j : Fin 96) (h : (57120+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57120+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57120 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 685453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57124 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 457001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57130 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 457049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 342799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57136 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 457097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 685669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 685717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57144 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57150 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9258463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57156 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 914513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57160 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5487457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57162 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 914609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57166 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2058013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57172 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1829537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57178 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 457433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57186 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8234929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57190 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 686293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57196 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1029547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57198 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57204 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2059381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57208 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57214 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1373161)⟩
end Erdos203Work.SmallBound
