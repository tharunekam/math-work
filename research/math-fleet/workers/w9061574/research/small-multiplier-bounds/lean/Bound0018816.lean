import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0018816 (j : Fin 96) (h : (18816+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18816+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 18816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 112939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18826 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 150617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18828 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 225949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18832 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1807969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18838 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 339103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18840 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 339139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18850 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 678637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18852 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 301649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18862 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 226357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18864 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 226381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 452857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18874 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 339751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18876 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2038717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18882 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18886 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 453289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18888 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18898 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 226813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113467)⟩
end Erdos203Work.SmallBound
