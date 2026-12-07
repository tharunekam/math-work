import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0058752 (j : Fin 96) (h : (58752+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58752+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 58752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 235013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 352543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1057663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 352579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58764 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 705181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58770 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1057879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58774 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 470201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58776 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3761729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58782 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 940529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58786 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 470297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1058203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58792 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3174823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 235181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1058383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58800 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 705613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 352831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58806 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 940913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 352867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58812 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 941009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58816 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1411609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 705829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 352939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 352951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58828 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58830 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 705973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58836 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 235349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 353047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58842 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 706117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58846 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3177739)⟩
end Erdos203Work.SmallBound
