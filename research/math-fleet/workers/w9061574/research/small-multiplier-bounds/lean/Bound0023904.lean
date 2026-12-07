import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0023904 (j : Fin 96) (h : (23904+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(23904+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 23904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23908 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 143467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23914 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 286981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 143503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23920 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23922 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 382769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23926 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 11628523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23928 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23932 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 574393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23934 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 382961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 287269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23940 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 861877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23944 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 191561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23946 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 143743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23958 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3881359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23962 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 143779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 143791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 143827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23974 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23976 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 383633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23980 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23982 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 383729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23986 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 575689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23992 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 863749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 143971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23998 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 431983)⟩
end Erdos203Work.SmallBound
