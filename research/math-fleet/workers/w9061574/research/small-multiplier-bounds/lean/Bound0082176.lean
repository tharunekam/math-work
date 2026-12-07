import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0082176 (j : Fin 96) (h : (82176+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82176+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 82176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 986197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82188 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11835217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82194 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82198 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1972777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82200 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7891297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82206 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82210 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 986533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82216 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4439719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82218 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5262017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82222 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 986749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82230 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1315697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82234 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82236 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1973689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82242 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1315889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82246 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8882677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82248 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 986989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82252 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1974073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82258 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1480663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82266 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2961613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493627)⟩
end Erdos203Work.SmallBound
