import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0073728 (j : Fin 96) (h : (73728+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73728+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 73728 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11944099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73734 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1327231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73738 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1327303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73744 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1769881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73752 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4720193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73756 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1770169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73758 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 295037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73764 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1180241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73768 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 590153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73770 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7082017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73776 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1327987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73780 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2656117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1328167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1328203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73792 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 885517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73794 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1180721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 885589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73810 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 590489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 295277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73822 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147647)⟩
end Erdos203Work.SmallBound
