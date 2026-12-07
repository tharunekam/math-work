import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0008640 (j : Fin 96) (h : (8640+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(8640+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 8640 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 155539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8644 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 51907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8656 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 69257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8658 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 155863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 51991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8668 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 208057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8674 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8676 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 416497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 104173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8682 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 208393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8686 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 69497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8688 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8698 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 69593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8700 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 156619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8704 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 156691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8706 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 139313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8712 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 139409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8716 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 69737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8722 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 104677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8724 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 104701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8728 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 69833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8730 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 52387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17471)⟩
end Erdos203Work.SmallBound
