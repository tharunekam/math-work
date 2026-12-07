import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0071712 (j : Fin 96) (h : (71712+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(71712+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 71712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71718 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1721257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71722 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2582029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71724 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 860701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71728 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1721497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71730 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1147697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71736 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1147793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 286973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71746 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 573977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71748 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1291483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71752 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 861037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71754 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2583181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71760 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1148177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71764 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5167081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71770 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 574169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71772 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71778 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71782 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71784 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71788 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1722937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 861541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71800 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 861613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71806 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1723369)⟩
end Erdos203Work.SmallBound
