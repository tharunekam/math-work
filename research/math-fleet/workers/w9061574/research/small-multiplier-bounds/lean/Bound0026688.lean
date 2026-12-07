import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026688 (j : Fin 96) (h : (26688+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26688+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 320269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26698 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 320389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26704 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26710 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 320533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26716 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 213737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26722 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 12987379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26724 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 481051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26728 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 213833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26730 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26734 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 213881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26740 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 213929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26742 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 641833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26748 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1444447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26754 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 321109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26760 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 428177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26778 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1285393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 321397)⟩
end Erdos203Work.SmallBound
