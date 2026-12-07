import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098688 (j : Fin 96) (h : (98688+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98688+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1184269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98692 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1184317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98694 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3553021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98698 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 14212657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1184413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1184461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98706 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 394829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98710 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98712 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7107337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98718 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7107769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98722 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5331043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1184749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98730 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98734 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2369641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98736 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1777267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1184893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98742 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1579889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98748 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1777483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1185109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98760 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1580177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98764 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 790121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98770 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 790169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98772 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98778 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7112089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98782 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197567)⟩
end Erdos203Work.SmallBound
