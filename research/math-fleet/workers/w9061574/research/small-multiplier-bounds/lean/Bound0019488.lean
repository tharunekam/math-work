import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019488 (j : Fin 96) (h : (19488+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19488+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 350803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 116959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19494 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 233941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19498 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 350983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19500 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1872097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19504 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 156041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 117043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19512 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 312209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19516 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 702613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19518 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 351343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19522 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19528 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 468697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19530 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 703117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19534 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 468841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 117223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19540 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 156329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19546 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 351847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 234589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 117331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 234733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19564 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 156521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19566 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 2817649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 117427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19572 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 469753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19576 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 469849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 117499)⟩
end Erdos203Work.SmallBound
