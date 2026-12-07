import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091584 (j : Fin 96) (h : (91584+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91584+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91584 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91588 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 732713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 549547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91596 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3297493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91602 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2198473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 549643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91612 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13192273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91618 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13193137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91620 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8795617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 549751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1649287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91632 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5864513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91636 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 733097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1099669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1099717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91644 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1099741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91648 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91650 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1466417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91654 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 733241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 549943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91660 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 733289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91662 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 549979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91666 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 11733377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91668 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91672 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2200153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91678 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 733433)⟩
end Erdos203Work.SmallBound
