import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0061440 (j : Fin 96) (h : (61440+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61440+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 61440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 245789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 737413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61452 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1474873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 737509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61462 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1475113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61470 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2950609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61474 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1475401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61476 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 245909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61486 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1106767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61488 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1475737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1475833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 245981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61498 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7871873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 369007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61504 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2952241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61506 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1476169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 369067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 369079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61516 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6643837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61518 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1476457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61522 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4429657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61524 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 738301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61530 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 738373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 369211)⟩
end Erdos203Work.SmallBound
