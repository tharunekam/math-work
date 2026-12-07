import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072768 (j : Fin 96) (h : (72768+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72768+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 291077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72774 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 291101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 873349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 436687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 873421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72786 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1164593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72790 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2620477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72792 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 291173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72796 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9318017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1310383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 436819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 436831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 873709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72810 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1310599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72814 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 873781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72816 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3932119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 291293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 436963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72828 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1310923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72832 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 436999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 437011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72840 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5244553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 437071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 437083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72852 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1748473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72856 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 20982817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 291437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72862 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3934603)⟩
end Erdos203Work.SmallBound
