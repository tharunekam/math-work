import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0073440 (j : Fin 96) (h : (73440+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73440+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 73440 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1321939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 440683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73450 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 31730833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73452 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 881437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1322227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 881509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73462 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2644669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73464 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73468 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 587753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73470 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5289913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73474 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1763401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 440863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73480 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 587849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73482 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1175729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73486 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 587897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 293957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73492 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73494 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3527761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73498 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1763977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73500 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7938109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73506 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73510 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1323199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73516 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1323307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73518 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1764457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73522 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73524 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2646901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73528 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3970567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 441187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73534 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2353121)⟩
end Erdos203Work.SmallBound
