import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0092256 (j : Fin 96) (h : (92256+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92256+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 92256 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 369029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92260 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92262 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1107157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92266 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4428817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 369077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92272 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2952737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92274 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1476401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92286 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9966997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92296 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1661347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92298 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 369197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92304 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3322981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92308 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2215417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92314 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 369269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92320 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1107853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92322 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 369293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92328 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4431793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92332 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3323989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 554011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92338 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 738713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92340 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1477457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92344 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1662211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92346 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4432657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92350 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184703)⟩
end Erdos203Work.SmallBound
