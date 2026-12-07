import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0030912 (j : Fin 96) (h : (30912+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30912+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 30912 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 123653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30916 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 247337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 123677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 185539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30924 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 123701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30928 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 247433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30930 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2227033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30936 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 556867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30940 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 247529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30942 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1113949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 185683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 371389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30952 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 990497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30954 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 123821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 371509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 185767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30964 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 557371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30966 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 743209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30970 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 247769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30972 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 495569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30976 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 8921377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30978 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 4460977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 123941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 185947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30996 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 123989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 186019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31006 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 248057)⟩
end Erdos203Work.SmallBound
