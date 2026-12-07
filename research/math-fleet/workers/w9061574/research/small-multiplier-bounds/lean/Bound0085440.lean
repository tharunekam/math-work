import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0085440 (j : Fin 96) (h : (85440+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(85440+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 85440 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1367057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1025413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 341813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1538227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1025509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85464 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3076741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85468 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2735009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1025653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85474 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9231301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85476 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1538587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85480 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3077317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85486 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2051689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85488 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 16413889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85494 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1367921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85498 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1538983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85500 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13851163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85506 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1539127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85512 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3078469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85518 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 342077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85522 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 342101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85528 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2052697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85530 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 24632929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85534 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4105681)⟩
end Erdos203Work.SmallBound
