import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0010944 (j : Fin 96) (h : (10944+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(10944+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 10944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10948 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 197083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10956 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 394453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 197299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10966 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 263209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10968 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 263257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10978 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 87833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10980 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 790633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10984 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 87881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 197767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 131893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10992 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11002 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 352097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 44021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 132109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 66067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 66103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11020 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 88169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11022 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 176369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11026 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1058593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11028 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 264697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11034 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 132421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22079)⟩
end Erdos203Work.SmallBound
