import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0092736 (j : Fin 96) (h : (92736+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92736+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 92736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 370949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92748 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13355857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92754 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1484081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92760 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1484177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92776 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5009959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1113349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92782 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92784 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92788 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2226937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92790 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1484657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92794 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5010931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92796 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2227129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92800 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 742409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92802 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 742457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92808 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 371237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92812 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2227513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92814 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92818 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2227657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92820 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3341557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92826 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1485233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 556987)⟩
end Erdos203Work.SmallBound
