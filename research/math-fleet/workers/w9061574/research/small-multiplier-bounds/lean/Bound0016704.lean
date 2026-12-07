import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016704 (j : Fin 96) (h : (16704+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16704+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 133673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16716 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 401209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16720 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 133769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16722 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 267569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16728 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 301123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 200797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16744 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 602821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16756 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 301627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16758 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 904987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16762 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 402313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16764 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16768 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 134153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16770 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1610017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16774 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 402601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16776 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 805297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 302167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16788 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16798 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33599)⟩
end Erdos203Work.SmallBound
