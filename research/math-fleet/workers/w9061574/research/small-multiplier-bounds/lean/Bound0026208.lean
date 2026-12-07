import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026208 (j : Fin 96) (h : (26208+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26208+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26208 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1887049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26218 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 471943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26230 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 472159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 104933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26236 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 629689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 629737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26242 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 314917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26244 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 419921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26248 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 314989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26250 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 315013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26254 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26260 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 840353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26266 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 5673673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26268 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 4255579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26274 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 5675401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26278 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 210233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 315373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26286 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 420593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26292 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 105173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26296 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1420039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 315589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26302 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 631273)⟩
end Erdos203Work.SmallBound
