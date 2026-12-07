import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0083808 (j : Fin 96) (h : (83808+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(83808+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 83808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1005709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83818 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1508743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83820 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1508779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83824 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1508851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83826 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4526659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83830 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83832 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4526983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83836 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 18108793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83838 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4527307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83842 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6036697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83844 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1006189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83850 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1341617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1006333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83866 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3019213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83868 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83874 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1342001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83884 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1509967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83890 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1510039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 503383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83898 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5369537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83902 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2684897)⟩
end Erdos203Work.SmallBound
