import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050688 (j : Fin 96) (h : (50688+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50688+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50688 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50692 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 21899377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50694 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 912511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50700 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2433649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50704 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50706 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 912727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50710 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 405689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 304279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 304303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50722 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 608677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50724 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 608701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 608749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50730 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 811697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 304411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50746 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 913447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 608989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50752 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4872289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50754 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 812081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50758 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 406073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50760 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2436529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50766 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1827613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50770 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 406169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50772 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 609277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 304663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50778 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 203117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 609397)⟩
end Erdos203Work.SmallBound
