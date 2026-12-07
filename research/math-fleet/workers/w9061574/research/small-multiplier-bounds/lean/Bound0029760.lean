import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0029760 (j : Fin 96) (h : (29760+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(29760+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 29760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 178567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29764 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 535771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 119069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 178627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 178639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29776 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 6431833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 357349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29782 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 357421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29788 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 238313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29790 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1429969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29794 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 238361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29796 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 476753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 178807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 178819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29806 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1073053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29808 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 119237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29814 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 357781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 357829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29820 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 536779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29826 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 715849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29830 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 357997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 537067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 358069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29842 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 954977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29844 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3223261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29854 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 238841)⟩
end Erdos203Work.SmallBound
