import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0011136 (j : Fin 96) (h : (11136+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(11136+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 11136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11140 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 133717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 66883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11148 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 602047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11152 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11158 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 89273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11160 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 200899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 133981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11172 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 134077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11176 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 89417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11178 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 268297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11182 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11184 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11188 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 89513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11190 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 134293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11194 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11200 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1209709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11206 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 89657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11208 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 1815859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11212 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 605503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11214 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 134581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11218 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 89753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11220 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 201979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11224 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 538801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11230 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 89849)⟩
end Erdos203Work.SmallBound
