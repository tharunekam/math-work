import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033600 (j : Fin 96) (h : (33600+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33600+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33600 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 604819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33606 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1209853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 201667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33612 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1815103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 268937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33618 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 806857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33622 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33624 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 538001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 403549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 201787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33634 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 201823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 201847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 403717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33646 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 269177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 134597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33654 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 403861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33658 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 807817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33660 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 403933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33664 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 403981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 134669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33672 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 808153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 202063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33678 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 606223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 202099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 134741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33688 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 269513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33690 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1212877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67391)⟩
end Erdos203Work.SmallBound
