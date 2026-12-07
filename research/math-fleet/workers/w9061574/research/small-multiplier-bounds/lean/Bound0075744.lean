import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0075744 (j : Fin 96) (h : (75744+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(75744+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 75744 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1211921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 454507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75754 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 606041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 303029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75762 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 303053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 454603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75768 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1818457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75772 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16366969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75774 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 909301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75778 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3637393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75780 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1364059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 454711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 454723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75790 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1364239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 454759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75796 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 24558229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75798 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10915057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75804 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1364491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75808 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2425889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75810 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7277857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75816 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2729413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 303293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75826 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1819849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75828 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4094767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 303341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 910069)⟩
end Erdos203Work.SmallBound
