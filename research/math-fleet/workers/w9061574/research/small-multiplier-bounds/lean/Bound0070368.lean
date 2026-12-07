import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0070368 (j : Fin 96) (h : (70368+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70368+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 70368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 844429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 422239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70374 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1266751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70378 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 422287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 422311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70386 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70390 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2252513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70392 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 844717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70396 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3801439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70398 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1267183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70402 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2252897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70408 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3379633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70410 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1126577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70420 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1267579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70422 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1690153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 422563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70434 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1267831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70438 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1690537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70440 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1267939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70446 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1127153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 422707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70452 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1127249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70456 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 563657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70462 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1691113)⟩
end Erdos203Work.SmallBound
