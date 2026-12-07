import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0042528 (j : Fin 96) (h : (42528+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(42528+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 42528 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3062089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42532 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2296783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 170141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42538 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 27565273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42544 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 170189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 170213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42556 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1021369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 510709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42562 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1362017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42564 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 681041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42568 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1362209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42570 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 681137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42574 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 340601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42576 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 766387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42588 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1022137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42592 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6900067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42598 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42600 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 511213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42604 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 511261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42606 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 24541633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42610 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 340937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42618 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2045713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42622 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85247)⟩
end Erdos203Work.SmallBound
