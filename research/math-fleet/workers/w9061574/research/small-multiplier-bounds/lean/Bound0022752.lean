import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0022752 (j : Fin 96) (h : (22752+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(22752+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 22752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 136519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22756 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 182057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22758 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1092433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 273157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22764 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 273181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22768 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2459053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 273253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 136651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22776 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 364433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22780 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 728993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22782 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1458113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22786 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 182297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 410203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22794 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1094161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22798 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22800 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 273613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22804 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 410491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22806 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 91229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22810 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 182489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22812 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 91253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22816 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 182537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22818 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1095313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22822 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 547753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 136951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22828 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 136987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22834 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 182681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 411067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 274093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22842 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 91373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22846 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2193313)⟩
end Erdos203Work.SmallBound
