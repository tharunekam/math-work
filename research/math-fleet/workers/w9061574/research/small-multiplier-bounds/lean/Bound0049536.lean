import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0049536 (j : Fin 96) (h : (49536+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49536+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 49536 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 792593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 198173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49546 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 396377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 198197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49552 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 594637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 198221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49560 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 14273569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 297403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49570 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1784557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 297439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49576 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 892387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49578 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1189897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49582 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1784989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49584 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 892531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49588 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 396713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 595093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49596 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 793553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 297607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 198413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49606 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1785853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 198437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49612 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1587617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 198461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49618 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 396953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 297727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49626 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 794033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49630 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 893359)⟩
end Erdos203Work.SmallBound
