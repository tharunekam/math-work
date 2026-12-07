import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040800 (j : Fin 96) (h : (40800+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40800+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40800 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 489613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 489733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40812 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6611707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40816 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 326537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40818 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 734743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40822 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40824 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 489901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40828 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 326633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40830 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 734959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 245023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40840 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 735139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40842 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 490117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 245083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40848 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 735283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 245131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40858 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 326873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40860 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 653777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40864 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 735571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40866 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40870 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 490453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40872 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 653969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40876 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 327017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40878 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 245299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40884 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 654161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40888 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5233793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40890 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 654257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40894 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 490741)⟩
end Erdos203Work.SmallBound
