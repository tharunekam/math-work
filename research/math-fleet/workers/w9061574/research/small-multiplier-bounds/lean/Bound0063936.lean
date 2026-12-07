import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0063936 (j : Fin 96) (h : (63936+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(63936+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 63936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63940 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 767293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63948 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1151083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63952 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1534873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63954 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1534921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 767509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 255869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63970 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13817737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63976 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2303173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 255917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63982 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 31095739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63984 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2303461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63990 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1023857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63994 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 511961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63996 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 255989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64000 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 512009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64002 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4608217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64006 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3456379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64008 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1152163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64012 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64014 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2304541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64018 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1152343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64020 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1024337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64026 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1024433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384187)⟩
end Erdos203Work.SmallBound
