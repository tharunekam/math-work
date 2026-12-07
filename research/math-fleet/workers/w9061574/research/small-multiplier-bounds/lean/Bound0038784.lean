import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038784 (j : Fin 96) (h : (38784+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38784+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38788 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 310313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38790 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 620657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38796 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 931129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38800 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 698419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38806 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 698527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38808 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 931417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38812 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2794537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38814 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38818 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 310553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38820 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 698779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38824 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 465901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38832 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 155333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38836 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 310697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 466069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38844 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 155381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38850 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 621617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 233143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38860 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 155453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38866 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1399213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38868 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2098927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38874 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 155501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38878 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 311033)⟩
end Erdos203Work.SmallBound
