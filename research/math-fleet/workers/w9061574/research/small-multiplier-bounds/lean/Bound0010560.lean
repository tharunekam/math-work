import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0010560 (j : Fin 96) (h : (10560+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(10560+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 10560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 190207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10570 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10572 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 126949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10584 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 169361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10590 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 169457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10596 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 169553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10602 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 169649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10606 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 84857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10612 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10618 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 191143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10624 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 191251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10626 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10630 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 85049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10638 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 42557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 127717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10644 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 383221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10648 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 85193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 63907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10654 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 191791)⟩
end Erdos203Work.SmallBound
