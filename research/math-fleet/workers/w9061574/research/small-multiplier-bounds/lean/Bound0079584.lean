import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079584 (j : Fin 96) (h : (79584+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79584+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 477511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 955093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79596 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2865493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79600 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 636809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 477619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79606 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1432927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 955309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79612 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79614 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1433071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79618 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 636953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 477727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79624 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 637001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79626 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7644193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79630 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3822289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79632 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1274129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 477823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79638 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 318557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79642 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79644 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 318581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79648 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2548769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 955813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79654 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79656 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 318629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79660 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2867797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 318653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79666 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 637337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79668 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 318677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 318701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79678 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 22947553)⟩
end Erdos203Work.SmallBound
