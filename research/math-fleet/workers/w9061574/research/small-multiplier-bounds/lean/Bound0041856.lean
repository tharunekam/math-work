import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0041856 (j : Fin 96) (h : (41856+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(41856+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 41856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 167429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41860 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 334889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41862 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 502429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41872 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2261143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41874 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 502501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41878 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 335033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41884 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 335081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41896 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1508293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 167597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41902 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1340897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 167621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41908 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 335273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41916 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 670673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41920 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41926 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 335417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41928 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 754723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 503197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 251611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41938 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 754903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41940 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 754939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41946 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2013457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83903)⟩
end Erdos203Work.SmallBound
