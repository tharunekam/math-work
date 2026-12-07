import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0049728 (j : Fin 96) (h : (49728+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49728+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 49728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 596749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 298399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49734 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 198941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49738 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1193737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49740 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2387569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49744 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 596941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 298483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49750 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1791037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49752 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7164433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49756 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 895627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49758 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 199037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49764 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 895771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49768 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1592609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 597253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49776 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 199109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49782 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3584377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 298723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49788 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2389873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 298759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 199181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49798 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 398393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49800 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 597613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49806 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2390737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49812 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 597757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49816 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5380237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49818 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3188417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49822 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 16142653)⟩
end Erdos203Work.SmallBound
