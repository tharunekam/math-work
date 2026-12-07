import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002592 (j : Fin 96) (h : (2592+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2592+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 15559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 15583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 31189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 15619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2604 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 41681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2608 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 20873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 15667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2616 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 125617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 15727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 15739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2626 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 21017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2628 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 63097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2632 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 94789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2634 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 47431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2640 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 42257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2644 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 31741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2650 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2656 6) h)
  · exact ⟨9,1,(by norm_num1 : Nat.Prime 4081153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2658 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 191449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 31957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 15991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 32029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2670 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 42737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2674 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 16087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2686 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 64489)⟩
end Erdos203Work.SmallBound
