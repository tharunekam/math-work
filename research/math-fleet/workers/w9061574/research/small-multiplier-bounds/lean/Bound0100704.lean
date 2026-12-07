import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100704 (j : Fin 96) (h : (100704+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100704+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1208461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1812763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100710 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4834129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 604291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 402869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100720 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9669217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 604339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100726 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3626173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100728 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2417497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1208797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 604411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100738 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 805913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100740 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3626677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100746 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1813447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100750 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 806009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100752 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3627109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100756 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1813627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100758 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 604579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100764 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100768 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 806153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100770 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4837009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 604651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100776 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3627973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100780 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 43537393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100786 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 806297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1209469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 604759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100798 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201599)⟩
end Erdos203Work.SmallBound
