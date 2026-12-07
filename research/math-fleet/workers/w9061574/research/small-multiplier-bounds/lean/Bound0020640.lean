import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0020640 (j : Fin 96) (h : (20640+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(20640+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 20640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 247693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20644 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 165161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20646 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 991057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 247813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20656 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 495769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20658 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 991633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20662 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20664 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 330641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20668 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 992113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20670 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 4464937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20674 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20676 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2233117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20682 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1489177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20688 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20700 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 331217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20704 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20706 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1987873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20710 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 248533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20712 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 497113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20718 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 372943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20728 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 165833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20730 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 331697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20734 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 248821)⟩
end Erdos203Work.SmallBound
