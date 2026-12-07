import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098784 (j : Fin 96) (h : (98784+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98784+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98784 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1185469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98794 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 28452961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98796 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98800 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 16005763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98802 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1185637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98808 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 14228497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98812 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3557269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98818 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1778743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98820 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3557557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98826 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1185997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98836 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 790697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98838 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5337307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 593059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 593071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98850 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4744849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98860 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 21353977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98866 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1779607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2372857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98872 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7118857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 593251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197759)⟩
end Erdos203Work.SmallBound
