import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031392 (j : Fin 96) (h : (31392+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31392+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 188359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31396 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 251177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31402 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 376837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 376933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31414 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 188491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 188527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31422 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 188563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31432 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 377197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31434 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 502961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31438 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 251513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31440 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2263753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31444 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 251561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 566227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31458 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2013377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 188791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 188827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31474 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 566551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 188863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31480 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 566659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31482 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31486 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 251897)⟩
end Erdos203Work.SmallBound
