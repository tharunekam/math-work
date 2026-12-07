import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0006912 (j : Fin 96) (h : (6912+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6912+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 6912 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6916 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 55337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6918 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 124543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6924 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6930 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 124759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6936 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6942 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6946 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 333457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 83389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6952 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6954 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 751141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6958 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 55673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 125299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6966 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 125407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6970 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 83653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6972 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 83869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6994 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 223841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7000 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 56009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42043)⟩
end Erdos203Work.SmallBound
