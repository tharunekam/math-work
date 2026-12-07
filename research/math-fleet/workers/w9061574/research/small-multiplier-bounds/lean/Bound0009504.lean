import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009504 (j : Fin 96) (h : (9504+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9504+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9504 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 152081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9508 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 171163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9510 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 456529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9514 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9520 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 342757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9528 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 457393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9532 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 228793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9534 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 228841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 114493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 114613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9552 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 611393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 172027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9558 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9562 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 114757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9574 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 114901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9576 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 229849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9582 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9586 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 76697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9588 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 172603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9598 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 307169)⟩
end Erdos203Work.SmallBound
