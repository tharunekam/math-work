import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0077760 (j : Fin 96) (h : (77760+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(77760+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 77760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 466567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77764 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2488481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 466603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77770 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2799757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77772 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2799829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77776 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1866649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 933349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 933397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 933421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77788 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 466747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77794 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2489441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77796 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 311189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77800 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 933613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 466819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77806 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1400527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77808 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 311237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77814 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 933781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77818 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2490209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77820 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 933853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 466951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77826 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1400887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77830 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77832 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1867993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1401067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 934069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77842 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 934117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77844 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7473121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77850 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1245617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77854 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8408341)⟩
end Erdos203Work.SmallBound
