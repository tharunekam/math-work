import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0056736 (j : Fin 96) (h : (56736+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(56736+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 56736 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 907793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56742 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 680917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56746 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 453977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 680989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56754 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 681061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1021663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56760 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2043397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56766 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1021807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 681253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56772 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 227093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56776 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5450593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56778 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3066067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56782 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56784 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4088521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56788 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 454313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56790 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 681493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 113591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56796 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 227189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56800 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 454409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56806 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2045053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56808 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 10907329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56812 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1363513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56814 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 681781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56818 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1818209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 340927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56824 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7273601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56826 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2045773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56830 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4091833)⟩
end Erdos203Work.SmallBound
