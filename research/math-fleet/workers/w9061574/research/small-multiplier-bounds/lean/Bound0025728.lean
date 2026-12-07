import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0025728 (j : Fin 96) (h : (25728+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(25728+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 25728 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 8336197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25732 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 823457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25734 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 463231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25740 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 463339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25744 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 823841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25746 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 463447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25752 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 309037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 309109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25770 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 7422049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25776 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 463987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 309469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25792 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 619033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 309541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25798 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 154807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25804 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1393471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25806 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2787157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25810 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 206489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25812 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 413009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25816 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 14870593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25818 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 619657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25822 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51647)⟩
end Erdos203Work.SmallBound
