import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014880 (j : Fin 96) (h : (14880+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14880+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14880 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1607149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14884 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 178621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14886 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 714577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14890 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 119129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14892 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 536149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14896 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 536293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14898 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 715153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14902 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 536509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14908 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14910 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 178933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14916 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14922 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 59693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14928 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 358297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14940 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 537877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 89671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14946 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 538093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14950 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 478433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 179437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14956 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 119657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14958 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 359017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 179581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14968 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 718513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14970 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1077913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14974 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 479201)⟩
end Erdos203Work.SmallBound
