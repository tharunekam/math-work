import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0089760 (j : Fin 96) (h : (89760+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89760+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 89760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 538567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89764 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 718121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 359069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89770 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 718169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89772 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2154553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89776 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1615987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89778 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14544199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1077397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 538711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89788 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89790 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3232477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89796 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1616347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89800 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89802 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1436849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 718457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89808 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4849687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89812 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2155513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89814 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1437041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89818 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6466969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 538927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89826 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2155849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 538987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1077997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89836 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4312177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 359357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89844 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1617211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89848 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1617283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 539107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89854 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 718841)⟩
end Erdos203Work.SmallBound
