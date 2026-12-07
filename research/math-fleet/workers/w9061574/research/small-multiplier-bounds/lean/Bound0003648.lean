import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0003648 (j : Fin 96) (h : (3648+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3648+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 3648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 43789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3654 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 14621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3658 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 175633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3660 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 43933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 14669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3672 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3678 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 14717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3682 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 132589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 14741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 44269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3696 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 88729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3700 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 355297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 14813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3706 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 88969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 66763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 22291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3718 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 29753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3720 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 178609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3726 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 89449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 44773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 44797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3736 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 89689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3738 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 14957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7487)⟩
end Erdos203Work.SmallBound
