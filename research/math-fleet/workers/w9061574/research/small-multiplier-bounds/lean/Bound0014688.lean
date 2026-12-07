import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014688 (j : Fin 96) (h : (14688+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14688+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14688 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 58757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14694 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1058041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 176413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14704 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14706 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 705937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14710 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 176557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14716 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 529813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 176629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 88339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 58901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14728 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 117833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14730 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1590949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 88411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 88423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14742 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 235889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14746 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 117977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14748 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 58997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14752 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 354073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14754 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 177109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14760 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1062793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14770 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 118169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14772 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 88663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14778 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 266023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14782 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29567)⟩
end Erdos203Work.SmallBound
