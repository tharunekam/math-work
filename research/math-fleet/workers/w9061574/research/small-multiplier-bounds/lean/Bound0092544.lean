import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0092544 (j : Fin 96) (h : (92544+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92544+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 92544 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1110541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 555307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92554 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2221321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92556 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3332053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92562 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 39987217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92566 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4998619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92568 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2221657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 555439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92574 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1666351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92578 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4443793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 555487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92584 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 740681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 555523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 370373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92596 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 60002857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1111189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92602 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5000563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92604 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 370421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92608 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2222617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1111333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 555691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92616 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2222809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92622 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 370493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1667287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92628 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5001967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 185267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92634 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 53357761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92638 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5002507)⟩
end Erdos203Work.SmallBound
