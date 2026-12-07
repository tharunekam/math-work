import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028704 (j : Fin 96) (h : (28704+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28704+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28704 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1033381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28708 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1378033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28710 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 459377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28714 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 516871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28716 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 516907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28720 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 229769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28722 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1034029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28726 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 517087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 344749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28734 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 114941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28738 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 517303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 344893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28744 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 229961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28746 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 689929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28756 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1552879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 345109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28764 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 345229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28770 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 460337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28774 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2071801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 172663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 172687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28786 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 690889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28788 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1842497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28794 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 460721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28798 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 230393)⟩
end Erdos203Work.SmallBound
