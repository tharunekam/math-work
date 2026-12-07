import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040608 (j : Fin 96) (h : (40608+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40608+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40608 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2192887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40612 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 974713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40614 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 487381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40620 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 649937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40624 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 325001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 731287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 243787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 243799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40636 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1462933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40638 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 487717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 243871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40648 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40650 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 731719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 243931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40656 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40660 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 487933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40662 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 650609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40668 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40672 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5856913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40674 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3904801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40684 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40696 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 19778743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40698 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 976777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244219)⟩
end Erdos203Work.SmallBound
