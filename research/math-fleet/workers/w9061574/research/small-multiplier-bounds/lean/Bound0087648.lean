import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0087648 (j : Fin 96) (h : (87648+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(87648+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 87648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1051789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87652 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4733263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87654 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87658 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2103817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87660 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4207729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87664 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2103961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87666 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1402673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87672 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 33666433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87678 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4208593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87682 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1052197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1052269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87690 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1403057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87696 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87700 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87702 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1052437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87706 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1578727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87708 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12630097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87712 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3157669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1052629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87720 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1578979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87724 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1579051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87726 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2105449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1052797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87738 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4737907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526459)⟩
end Erdos203Work.SmallBound
