import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043776 (j : Fin 96) (h : (43776+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43776+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43776 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 700433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43780 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 350249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 525397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 262723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43788 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2101873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 525541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 788383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 262807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43804 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1401761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43806 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43812 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 701009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43816 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4732237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43822 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2366443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43824 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1577701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43828 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 525949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43830 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 788959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43836 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43840 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43842 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 526117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 263083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 526189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 263119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43854 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 701681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 263167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 263191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43866 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 12633697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87743)⟩
end Erdos203Work.SmallBound
