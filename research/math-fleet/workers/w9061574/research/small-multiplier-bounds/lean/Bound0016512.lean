import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016512 (j : Fin 96) (h : (16512+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16512+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16518 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 892027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16524 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 198301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16528 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 132233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16530 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 595117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16534 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16546 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1588513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 198589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16566 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 795217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16570 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 7158673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16572 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16576 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 397849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16578 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 397897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 198997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 199021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16590 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1194553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16596 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 796657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 99643)⟩
end Erdos203Work.SmallBound
