import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091488 (j : Fin 96) (h : (91488+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91488+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1097869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91492 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2927777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91494 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4940731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91498 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91500 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 44469487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91504 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 732041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91506 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91516 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1647307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91518 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91522 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91524 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1098301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91530 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1098373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91534 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2196841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91536 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2196889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 549247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91546 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1647847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91548 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2197177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91552 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 549319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91560 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1464977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 549391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91570 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4395409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91572 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91576 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 732617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91578 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4395793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91582 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183167)⟩
end Erdos203Work.SmallBound
