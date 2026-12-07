import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019776 (j : Fin 96) (h : (19776+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19776+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19776 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 711973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19786 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 949777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19788 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 474937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19792 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 633377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19798 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 158393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19800 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 316817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 118831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19806 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19812 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1902049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 118903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19818 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1426969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 237877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19824 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19828 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19830 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 237973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19836 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19842 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 317489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 238237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19860 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 317777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19866 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1907233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119227)⟩
end Erdos203Work.SmallBound
