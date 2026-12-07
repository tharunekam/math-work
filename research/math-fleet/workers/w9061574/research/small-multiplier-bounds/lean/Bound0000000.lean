import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000000 (j : Fin 96) (h : (0+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(0+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 0 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191)⟩
end Erdos203Work.SmallBound
