import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0047712 (j : Fin 96) (h : (47712+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(47712+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 47712 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 763409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47716 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 381737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 572629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47722 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1527137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 190901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 572749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47730 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4582177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47736 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 859267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 286459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 286483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47748 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 190997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47754 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47758 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 382073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47760 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2292529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47766 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 764273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 573253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47772 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 573277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47776 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 859987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47778 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1146697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47782 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1146793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47784 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47788 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1529249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47790 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 573493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 286771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47796 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47800 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47802 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 573637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 382457)⟩
end Erdos203Work.SmallBound
