import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0051648 (j : Fin 96) (h : (51648+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(51648+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 51648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 206597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 309931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51658 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51660 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 13225217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51664 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 619981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51666 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 826673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51672 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1240153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51676 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 413417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51678 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2480593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51682 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 620197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51688 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 8373619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51690 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1860877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 930547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 620413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 206813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 930763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51712 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1654817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51718 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 413753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51720 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 827537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 206909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51730 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 413849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 206933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 620869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310459)⟩
end Erdos203Work.SmallBound
