import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000960 (j : Fin 96) (h : (960+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(960+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 960 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 15377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 966 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 15473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 976 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 7817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 982 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 23593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 984 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 11821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 990 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 17839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 994 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 11941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 996 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 12109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1012 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1020 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 12253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1030 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1036 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 8297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1038 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 4157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 6271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1050 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 12613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 2111)⟩
end Erdos203Work.SmallBound
