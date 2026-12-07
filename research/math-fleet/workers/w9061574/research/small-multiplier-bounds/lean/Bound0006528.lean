import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0006528 (j : Fin 96) (h : (6528+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6528+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 6528 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 470089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6538 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 52313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6540 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 313969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6544 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 52361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6552 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 104849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6558 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6568 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 52553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 78853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6576 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6586 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 52697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6592 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6594 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 1266241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6598 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 316753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6606 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 118927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 39703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6618 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 423617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6622 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 635809)⟩
end Erdos203Work.SmallBound
