import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0097728 (j : Fin 96) (h : (97728+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(97728+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 97728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1172749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1172797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97734 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1759231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1172893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97750 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 782009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97752 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1564049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1759663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97764 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1173181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97774 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1173301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97776 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1759987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97780 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1173373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 391133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1760203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97792 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3520549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1173541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97798 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97800 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1760419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97804 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1760491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97806 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1760527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97810 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 782489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97812 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1565009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1173829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 586939)⟩
end Erdos203Work.SmallBound
