import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0027552 (j : Fin 96) (h : (27552+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27552+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 27552 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 440849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27558 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 110237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 110261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27568 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 220553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 330853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27574 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 992701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 330997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27588 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1765697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27594 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 331141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27598 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 220793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27600 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 331213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27604 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 220841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27606 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 441713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27612 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 662713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27618 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 110477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 662953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 110501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27630 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 442097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27636 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 442193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 331693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27642 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 110573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 165883)⟩
end Erdos203Work.SmallBound
