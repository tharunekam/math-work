import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064512 (j : Fin 96) (h : (64512+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64512+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64512 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6193249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64516 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1548409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 774229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64522 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1548553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 258101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64528 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 516233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 387187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64534 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2065121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64536 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3097777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 258173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64546 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 516377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 258197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64552 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6197089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 774661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 774733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64564 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 516521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 387403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 774853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64572 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2324629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 387463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 258317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 774997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64584 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2325061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64588 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 516713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64590 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1033457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64594 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2067041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 258389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64600 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 49613569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 258413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64606 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1162927)⟩
end Erdos203Work.SmallBound
