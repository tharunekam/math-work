import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0051552 (j : Fin 96) (h : (51552+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(51552+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 51552 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 618637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51556 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 412457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51558 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 206237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51562 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1237513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 309391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51568 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 39604993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51570 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4950817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51574 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 928351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51576 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1237849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51580 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1856917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 618997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 309523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51588 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1238137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 309559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 309571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51598 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 412793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51600 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 928819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51604 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 619261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51606 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 928927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 309667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51612 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7432273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51616 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 29731393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51618 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 206477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51622 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 619477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 206501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51628 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 413033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51630 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 619573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 309811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 309823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51640 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 413129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51642 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 826289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 929647)⟩
end Erdos203Work.SmallBound
