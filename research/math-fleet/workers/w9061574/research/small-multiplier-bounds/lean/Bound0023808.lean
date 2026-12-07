import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0023808 (j : Fin 96) (h : (23808+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(23808+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 23808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 285709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23812 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 285757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23818 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23820 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3859003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23824 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 428851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 142963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23830 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 190649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 285997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23836 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1287199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23838 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 572137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23842 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 572233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23844 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 429211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 143107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23860 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 190889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23862 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1288603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23866 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 859213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23868 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 429643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23872 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 143239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23874 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 382001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23878 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 191033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 143287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23884 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 429931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23890 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 860077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23892 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1529153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23896 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 430147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47807)⟩
end Erdos203Work.SmallBound
