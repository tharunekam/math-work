import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0046464 (j : Fin 96) (h : (46464+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46464+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 46464 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4460641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46468 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1487009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 278827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46476 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1115449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46480 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1673317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46482 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1673389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46486 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 371897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46492 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46494 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 743921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46498 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2510947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 279007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46504 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1674181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46506 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 744113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46510 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 13395169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46512 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2511703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46516 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 372137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46518 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5024053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46522 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46524 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 837451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 279187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 279211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 186149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46542 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1117033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46546 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 372377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46548 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1117177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46552 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1117273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 558661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46558 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 372473)⟩
end Erdos203Work.SmallBound
