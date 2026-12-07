import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0071520 (j : Fin 96) (h : (71520+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(71520+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 71520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71524 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 858301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71526 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1287487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71532 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 858397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71538 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1716937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 858589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71550 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 34773787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71554 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71556 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2576053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71562 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 858757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71566 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1717609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71568 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4580417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71572 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 858877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71586 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1145393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 429547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71592 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 13745857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71596 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 572777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71598 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71602 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1718473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71604 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71608 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5155849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71610 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5155993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71614 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 859381)⟩
end Erdos203Work.SmallBound
