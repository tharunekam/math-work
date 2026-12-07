import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081504 (j : Fin 96) (h : (81504+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81504+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81504 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1304081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81510 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7825057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81514 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 652121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81516 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1304273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 489127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 978277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81526 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 652217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 978349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81532 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1956793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 326141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81538 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1467703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81540 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3913969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81544 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 652361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 326189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81550 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1467919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81552 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2935909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 489343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81558 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5219777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81564 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5872681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81568 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5872969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 489427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81576 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 326309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 489487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 978997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81586 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3916177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81588 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1468603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81592 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 979117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 489571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81598 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163199)⟩
end Erdos203Work.SmallBound
