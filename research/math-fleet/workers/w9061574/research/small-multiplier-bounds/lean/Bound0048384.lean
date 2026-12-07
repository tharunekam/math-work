import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048384 (j : Fin 96) (h : (48384+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48384+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48384 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 193541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48394 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 387161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 580813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48408 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7842259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48412 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48414 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 580981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48418 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 581029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48426 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 774833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48430 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 387449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48432 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 581197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 193757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48448 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 6201473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48454 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 872227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 581557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 193877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48474 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 581701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96959)⟩
end Erdos203Work.SmallBound
