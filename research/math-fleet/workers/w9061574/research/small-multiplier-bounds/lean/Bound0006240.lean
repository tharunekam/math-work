import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0006240 (j : Fin 96) (h : (6240+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6240+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 6240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 37447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6246 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6256 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 150169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 37591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 75253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6274 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 112951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 37663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6280 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 301489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 37699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 113167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6288 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 905617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6292 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 226549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6294 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 75541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6298 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 113383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6300 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 680509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6310 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 201953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6316 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 151609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6318 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 303313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 25301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 37987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12671)⟩
end Erdos203Work.SmallBound
