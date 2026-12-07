import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0022944 (j : Fin 96) (h : (22944+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(22944+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 22944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 91781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22948 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 183593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22954 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 275461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 413299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22962 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 551113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22968 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 413443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22972 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 275677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22974 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 413551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22978 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22980 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 275773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22986 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 551689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22992 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 275917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 137983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 91997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23002 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 276037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23004 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1104241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23008 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 184073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23010 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 414199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23014 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 276181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23016 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 368273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23020 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 828757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 138139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 138163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23028 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1658089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23032 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 552793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23034 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 552841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 414703)⟩
end Erdos203Work.SmallBound
