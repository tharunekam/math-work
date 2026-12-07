import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0061152 (j : Fin 96) (h : (61152+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61152+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 61152 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 978449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61156 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 489257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61158 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 733981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61168 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3303127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61174 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 26427601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61176 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13214233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61182 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61188 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1101403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61194 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61198 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61210 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 489689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61212 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 734557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61216 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3305719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61222 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9918127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61228 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 489833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61230 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1102159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61234 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61236 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3306799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61240 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2204677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61242 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 979889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61246 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 489977)⟩
end Erdos203Work.SmallBound
