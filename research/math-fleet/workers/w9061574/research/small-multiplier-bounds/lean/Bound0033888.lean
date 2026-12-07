import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033888 (j : Fin 96) (h : (33888+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33888+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33888 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1626673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 406717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 406789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33900 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 610219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 203431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33906 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 610327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33910 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 271289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33912 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2441737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33916 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 4341377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33918 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 610543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33922 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2442457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33924 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33928 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 407149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33930 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1628689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33934 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 407221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33936 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 610867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 203659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33946 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1629457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33948 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3666493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 407437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33954 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 543281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 407509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 203767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33966 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 815209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33972 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33976 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 611587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33978 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 4892977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67967)⟩
end Erdos203Work.SmallBound
