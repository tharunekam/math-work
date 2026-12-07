import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0059712 (j : Fin 96) (h : (59712+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(59712+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 59712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59716 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1074907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59722 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59724 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 955601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59728 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4300489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59730 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 955697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59734 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 477881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59748 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4301929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59752 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 19359973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 717109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59760 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 717133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 239069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59770 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 478169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59772 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1434553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59776 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2869297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59778 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 22955137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 717397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1076203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59800 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2152837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59802 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 956849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59806 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3229579)⟩
end Erdos203Work.SmallBound
