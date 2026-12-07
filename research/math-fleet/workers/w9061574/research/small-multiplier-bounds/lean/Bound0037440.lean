import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0037440 (j : Fin 96) (h : (37440+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(37440+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 37440 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1347877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 224683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37452 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 449437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 224743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 449557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37464 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 449629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 449653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37474 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 674551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37476 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 149909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 449773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37482 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 449797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37486 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 674767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37488 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2399297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37492 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1199777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37494 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 449941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37498 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 299993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37500 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3600097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37506 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 900169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 225067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 150053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37516 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 300137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37518 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 150077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 450277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37524 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 450301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37528 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 300233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37530 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 675559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37534 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 450421)⟩
end Erdos203Work.SmallBound
