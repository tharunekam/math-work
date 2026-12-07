import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0041568 (j : Fin 96) (h : (41568+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(41568+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 41568 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2660417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 249439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 166301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41578 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 997897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41580 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 498973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 499021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 166349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41590 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 332729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41592 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 499117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 249583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 499189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41602 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41604 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2662721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41608 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41610 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1497997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 249703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41622 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1498429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 249763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 499549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41634 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 166541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 499669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 499693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 249871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41646 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 666353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41650 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 333209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 166613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 249943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41658 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 749863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 499957)⟩
end Erdos203Work.SmallBound
