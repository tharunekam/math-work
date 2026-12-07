import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0035712 (j : Fin 96) (h : (35712+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(35712+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 35712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 428557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35716 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 642907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 428629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35722 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 428677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35728 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2572489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35730 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5788423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 142949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 142973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35748 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 857977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35758 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 286073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35760 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 572177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35764 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 429181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35770 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 643879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35772 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 429349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 429397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35784 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 429469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35790 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 572657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 214807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35802 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 859273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 286457)⟩
end Erdos203Work.SmallBound
