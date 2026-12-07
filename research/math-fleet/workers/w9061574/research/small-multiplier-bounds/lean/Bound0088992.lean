import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088992 (j : Fin 96) (h : (88992+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88992+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 533959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88996 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2135929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88998 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12815857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 534019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89004 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1068061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89008 6) h)
  · exact ⟨1,6,(by norm_num1 : Nat.Prime 129775123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89010 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1424177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 534091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89016 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9613837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89020 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 712169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89022 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89026 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1602487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89028 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4273393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89038 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1068469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89040 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14424643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89044 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 534283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89050 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89052 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1424849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89056 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1603027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1068709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89064 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89068 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6412969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89070 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1603279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89076 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3206773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89080 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 38482993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 356333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89086 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 712697)⟩
end Erdos203Work.SmallBound
