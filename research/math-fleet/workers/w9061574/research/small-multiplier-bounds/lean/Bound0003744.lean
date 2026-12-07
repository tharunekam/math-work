import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0003744 (j : Fin 96) (h : (3744+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3744+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 3744 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 59921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 45013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3762 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3766 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 30137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3774 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3780 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 60497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3784 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 90841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3792 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 45589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3804 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 68491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3808 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 121889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3810 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 137197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3814 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 122081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3822 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 61169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3828 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 45949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3832 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 620947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3838 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 30713)⟩
end Erdos203Work.SmallBound
