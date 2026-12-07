import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079200 (j : Fin 96) (h : (79200+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79200+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 475207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79204 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 950461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 475243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79210 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3802129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 316853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79216 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1901209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79218 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 15210049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79222 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1901353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 475351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79228 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 633833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79230 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7606177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79234 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1426231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79236 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3803377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79240 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2852677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79242 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1901833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 475483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79248 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11411857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79258 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79260 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1268177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79264 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3804721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79266 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1426807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79270 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 634169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 475639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79276 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1426987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79278 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3805393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79282 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79284 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2854261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79288 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 634313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79290 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5708953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158591)⟩
end Erdos203Work.SmallBound
