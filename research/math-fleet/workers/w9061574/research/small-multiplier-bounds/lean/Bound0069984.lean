import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069984 (j : Fin 96) (h : (69984+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69984+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 279941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69988 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 559913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69990 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1119857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69996 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3359857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70000 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1260019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70006 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3360337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70008 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70012 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1680313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70014 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70018 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1680457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70020 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 840253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70024 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5041801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 420163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70030 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 560249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70032 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1120529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70036 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 560297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70038 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4482497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70042 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1681033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 420271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70048 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 560393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 420307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70056 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70066 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 34052563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70068 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 420439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70074 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3784051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140159)⟩
end Erdos203Work.SmallBound
