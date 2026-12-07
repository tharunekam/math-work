import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0022560 (j : Fin 96) (h : (22560+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(22560+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 22560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22572 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1625257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22578 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 406423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22582 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 541993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22590 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 813277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22596 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 813493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22602 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 361649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22606 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1085137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22612 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 271357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22614 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 542761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 271429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22624 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 181001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 407287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22636 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 543289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22638 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 407503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22644 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1222831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22648 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 181193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22650 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1087249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22654 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 271861)⟩
end Erdos203Work.SmallBound
