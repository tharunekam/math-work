import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0054720 (j : Fin 96) (h : (54720+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(54720+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 54720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 328327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54726 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1313449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54730 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 437849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54732 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3940777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54736 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7882129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54738 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2627473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54742 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 656917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54744 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1313881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 656989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54750 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 876017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54754 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 657061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 328543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54760 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1752353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54762 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54766 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 985807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54768 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 10515649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 328651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54778 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 438233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 328687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54784 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 438281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54786 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 876593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54792 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3506753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54796 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 438377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 657589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54802 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 8878087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54804 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 657661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54810 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 986599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54814 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 328891)⟩
end Erdos203Work.SmallBound
