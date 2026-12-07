import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043968 (j : Fin 96) (h : (43968+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43968+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43968 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 791443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43972 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4221409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43974 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 527701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43978 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43980 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2111089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 263911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43986 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 175949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43990 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 351929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43992 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1583749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 263983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43998 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2111953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44002 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44010 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 704177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 792307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44026 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 352217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44028 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2113393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44032 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1056793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44040 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 704657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44044 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 352361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44050 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 352409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44062 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7138207)⟩
end Erdos203Work.SmallBound
