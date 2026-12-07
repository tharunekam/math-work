import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004512 (j : Fin 96) (h : (4512+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4512+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4512 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 243703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4518 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 54277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4524 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 162901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4530 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 72497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 54493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4548 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 81883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4552 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 163909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4554 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 109321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4558 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 36473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4564 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 82171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4572 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 54877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4576 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 82387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 54949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4582 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 329977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4584 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4588 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 36713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4590 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 220369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4594 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 36761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 18413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4606 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 36857)⟩
end Erdos203Work.SmallBound
