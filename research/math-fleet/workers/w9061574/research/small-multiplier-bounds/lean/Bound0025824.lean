import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0025824 (j : Fin 96) (h : (25824+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(25824+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 25824 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 413201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25828 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25830 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 11158993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25834 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 310021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25836 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 103349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25840 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25842 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 310117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25848 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 620377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25854 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 103421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25870 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 465679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25872 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1655873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25876 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 207017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25878 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 621097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25884 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 465931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25888 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 207113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 310693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25902 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 103613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25908 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 25183549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25914 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 414641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51839)⟩
end Erdos203Work.SmallBound
