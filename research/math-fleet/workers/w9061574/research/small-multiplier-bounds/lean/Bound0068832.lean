import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0068832 (j : Fin 96) (h : (68832+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(68832+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 68832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 825997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1239067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 275357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68842 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2478349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 413071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68850 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1239319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68854 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 550841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 413143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68860 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 275453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68866 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 550937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68868 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1239643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68872 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 826477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 413251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 826549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68880 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2479717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68884 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 275549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68890 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 551129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68892 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 275573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68896 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9921169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68898 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3307153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68902 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2480509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68904 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1102481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68908 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1240363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68910 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1240399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68916 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 275669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 413527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68922 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1654153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68926 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3308497)⟩
end Erdos203Work.SmallBound
