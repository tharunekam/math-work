import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0059424 (j : Fin 96) (h : (59424+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(59424+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 59424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 237701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 713149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59430 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 11410753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59434 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2139661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 237749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 356647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59442 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 951089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59446 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 45655297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59448 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 713389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 237821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 713509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 713533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59464 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 356803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 713653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59472 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8564113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59476 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6423517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59478 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2854993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59482 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59484 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3212191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1070803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 356947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59494 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 713941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59496 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1070947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59500 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 476009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59502 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 714037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59506 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1428169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59508 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59514 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2142541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59518 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119039)⟩
end Erdos203Work.SmallBound
