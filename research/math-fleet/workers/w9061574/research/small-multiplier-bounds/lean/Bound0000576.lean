import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000576 (j : Fin 96) (h : (576+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(576+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 576 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 582 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 586 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 10567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 592 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 594 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 598 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 4793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 3607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 3631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 3643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 610 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 612 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 14713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 4937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 618 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 3739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 624 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 11251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 630 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 7573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 634 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 5081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 7717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 646 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 23293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 7789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 654 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 658 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 3967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 664 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 11971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4027)⟩
end Erdos203Work.SmallBound
