import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036192 (j : Fin 96) (h : (36192+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36192+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 144773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36196 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 289577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 434389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 217219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36204 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 434461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 434509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36210 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1303597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36214 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36216 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 579473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36220 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1159073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 217339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 217363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 144917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36234 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 144941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36238 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1159649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36240 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 652339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36244 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 652411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36246 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 652447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36252 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 217519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36256 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 290057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 217579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36264 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 435181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36268 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2611369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36270 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2611513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36274 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 217687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36286 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 870889)⟩
end Erdos203Work.SmallBound
