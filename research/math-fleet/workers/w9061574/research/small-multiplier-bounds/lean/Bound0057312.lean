import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057312 (j : Fin 96) (h : (57312+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57312+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57316 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1031707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 687829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57330 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2063917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57336 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1032067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57340 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 458729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 344083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57348 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1376377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57352 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1835297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57354 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1032391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 688309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 344167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57364 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 458921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57370 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 688477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 344263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57378 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3672257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57382 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4131577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 688621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57388 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 459113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 344347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 344371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57400 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 459209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 459257)⟩
end Erdos203Work.SmallBound
