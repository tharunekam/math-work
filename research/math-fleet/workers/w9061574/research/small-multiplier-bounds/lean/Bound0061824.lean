import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0061824 (j : Fin 96) (h : (61824+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61824+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 61824 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 247301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61828 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3338767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61830 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 741973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61834 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 17808481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61836 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5936353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61840 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1978913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61842 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 742117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 371083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61848 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1484377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61854 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 247421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 742333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61864 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61866 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 989873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 371227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61872 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2227429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61876 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 495017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 742549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 371299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 371311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61888 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 495113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61890 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1114039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 371383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61902 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 247613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61906 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2971537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 742909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 371479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 371491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61918 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1486057)⟩
end Erdos203Work.SmallBound
