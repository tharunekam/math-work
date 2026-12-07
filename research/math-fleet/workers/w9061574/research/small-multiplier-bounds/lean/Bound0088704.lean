import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088704 (j : Fin 96) (h : (88704+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88704+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88704 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3193381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 709673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 532267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 354869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 532327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88722 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2129353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88726 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 709817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88728 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2129497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88734 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3194461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88738 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 709913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 532447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88744 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1064941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88746 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1597447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88750 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 710009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88752 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1065037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88756 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2130169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88758 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 355037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88762 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2840417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88764 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4260721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88770 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4261009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88774 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1597951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88776 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 355109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 532687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88782 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3196189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1598167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1065469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88792 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6393097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 532771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88798 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4262353)⟩
end Erdos203Work.SmallBound
