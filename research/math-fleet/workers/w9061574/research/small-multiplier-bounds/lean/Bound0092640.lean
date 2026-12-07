import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0092640 (j : Fin 96) (h : (92640+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92640+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 92640 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4446769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92644 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1667647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92650 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 370613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92656 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4447537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92658 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1667863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92664 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 370661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92668 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4448113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92676 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 23725313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92682 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1112197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1112269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92694 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1112341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92698 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 741593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1112413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92704 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 741641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92716 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5006719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92718 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1668943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92722 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1112677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92728 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 741833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92730 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1483697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92734 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1112821)⟩
end Erdos203Work.SmallBound
