import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0070560 (j : Fin 96) (h : (70560+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70560+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 70560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 846733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 846949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 846997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70584 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1270531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70594 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 564761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70600 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 847213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70606 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2541853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 847309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70612 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 34317919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 282461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70618 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3389713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70632 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3814183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70638 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1271503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 423859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70644 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 847741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 847789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 847813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70654 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141311)⟩
end Erdos203Work.SmallBound
