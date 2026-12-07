import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081792 (j : Fin 96) (h : (81792+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81792+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81792 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 981517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 490783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81798 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5235137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81802 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 981637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81804 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1472491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81808 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8835373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81810 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1308977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81814 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 490891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81816 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1309073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81822 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7855009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81826 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2945773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 327317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81832 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4418983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81834 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 982021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81840 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13258243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81844 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5892841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 491083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81850 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 982213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81852 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5893417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81856 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1964569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81858 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1964617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81862 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7858849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81864 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 982381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1964857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81870 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 982453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 491251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81876 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1310033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81880 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 982573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 491299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81886 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1965289)⟩
end Erdos203Work.SmallBound
