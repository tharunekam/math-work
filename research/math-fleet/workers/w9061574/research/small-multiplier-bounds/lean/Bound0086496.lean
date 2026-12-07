import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086496 (j : Fin 96) (h : (86496+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86496+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 518983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86500 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 692009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86502 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 346013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86506 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 56056537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86508 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4152433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86512 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1038157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 519091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86518 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86520 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1038253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 519151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86526 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1384433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86530 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 692249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86532 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 346133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86536 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 692297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86538 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9346213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86544 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2077081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 519307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86554 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 692441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86556 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1384913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86560 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1558099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86562 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1038757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86566 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 692537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86568 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 346277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86572 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2077753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86574 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1558351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86578 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1558423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 519487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1039021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 346349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173183)⟩
end Erdos203Work.SmallBound
