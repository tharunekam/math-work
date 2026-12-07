import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0030816 (j : Fin 96) (h : (30816+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30816+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 30816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 123269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 369877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30826 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 554887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30828 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 554923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 123341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30838 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 246713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30840 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 493457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 185071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30846 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 740329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30852 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 740473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30856 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1666279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30858 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1666387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 740713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30864 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1666711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30868 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 987809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30870 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 493937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30876 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1111573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30880 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1482289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 185299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 185323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30888 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 741337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 185359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 123581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30898 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 247193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 370813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30904 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 247241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30906 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 556327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 185467)⟩
end Erdos203Work.SmallBound
