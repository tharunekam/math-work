import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069888 (j : Fin 96) (h : (69888+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69888+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69888 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 279557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69894 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4473281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69898 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1258183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 838813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69904 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1258291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 419443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 419467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69912 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2516869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69916 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1678009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69918 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 839029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69922 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1678153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69924 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11327851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69928 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1258723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69930 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5035033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 419623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69942 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5035897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69946 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 559577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69948 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1678777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69952 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69954 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1119281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69958 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 559673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1259299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 419791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 419803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69972 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5038057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69976 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3778759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69978 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4478657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139967)⟩
end Erdos203Work.SmallBound
