import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0017472 (j : Fin 96) (h : (17472+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(17472+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 17472 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 629029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17476 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 419449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17478 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 314623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17482 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 5664493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17484 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17488 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 559649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17496 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 419929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17500 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 140009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 105019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17506 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 140057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17508 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 210109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 210229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17520 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 280337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17526 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 841297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17530 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 140249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 105199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17536 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 140297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17542 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 421033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17544 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17550 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 280817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17554 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 105367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 105379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17566 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 421609)⟩
end Erdos203Work.SmallBound
