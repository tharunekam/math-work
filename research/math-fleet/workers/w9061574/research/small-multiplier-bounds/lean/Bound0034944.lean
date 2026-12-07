import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0034944 (j : Fin 96) (h : (34944+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(34944+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 34944 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 629011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34948 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 419557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34966 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3356833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34968 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3776653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34972 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 839353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 139901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34978 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34984 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 419821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 629767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 419893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 209983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34998 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 6719809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35010 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1680529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35014 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 280121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35016 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 140069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 210139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35026 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 11348749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35028 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 420349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35034 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 420421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70079)⟩
end Erdos203Work.SmallBound
