import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062784 (j : Fin 96) (h : (62784+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62784+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 753421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62788 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3013873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62790 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1004657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62796 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3391039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62806 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1130527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62808 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 10175059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 251261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62818 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 376963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62830 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4523833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62832 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1507993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62836 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2262133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62838 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1131103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 377071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62848 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3016753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62850 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1005617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 251429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 754333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62862 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2263069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62866 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 502937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62868 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 251477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62872 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1508953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62874 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 251501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 754549)⟩
end Erdos203Work.SmallBound
