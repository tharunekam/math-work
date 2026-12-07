import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0020736 (j : Fin 96) (h : (20736+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(20736+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 20736 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 497689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20746 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 373447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20748 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20754 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 332081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20764 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 249181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20766 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 332273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20772 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 83093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20776 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 373987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20778 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 83117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 249421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20788 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20790 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 374239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20800 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 166457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20808 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2247373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20814 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 333041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20818 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1498969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20820 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 249853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20826 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 333233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 124987)⟩
end Erdos203Work.SmallBound
