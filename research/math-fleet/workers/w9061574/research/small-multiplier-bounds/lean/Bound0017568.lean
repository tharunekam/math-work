import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0017568 (j : Fin 96) (h : (17568+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(17568+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 17568 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 316243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17572 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 562337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17574 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 210901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17580 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 281297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17586 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 316567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17590 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 140729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17596 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 950239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17598 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 316783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 105619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17604 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 316891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17608 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 563489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 105667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 105691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17616 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 3805273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 105727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17622 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 2854927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17626 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 634573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17628 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 317323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17634 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 317431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 211693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17644 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 70589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 105907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17652 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1694689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 105943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17658 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1271449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35327)⟩
end Erdos203Work.SmallBound
