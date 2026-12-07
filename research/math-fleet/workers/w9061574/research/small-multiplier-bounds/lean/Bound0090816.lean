import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0090816 (j : Fin 96) (h : (90816+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(90816+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 90816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 544927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1089877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 544963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90834 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1090021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90838 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4360273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90840 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1453457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90844 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2180281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90846 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1453553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90850 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 726809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90852 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4906063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 545143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90862 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3271069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90864 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1090381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90868 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90870 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3271357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90876 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4907359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90882 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90886 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8725153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90888 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90898 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2181577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90900 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1454417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90904 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 727241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 545443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90910 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 727289)⟩
end Erdos203Work.SmallBound
