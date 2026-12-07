import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0029856 (j : Fin 96) (h : (29856+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(29856+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 29856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 119429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29860 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29862 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 477809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 358429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29874 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 478001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29878 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3226933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29884 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 119549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29890 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 956513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29892 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2869729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29898 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2152729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29902 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2870689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29904 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 358861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29908 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 239273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29910 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 538399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29914 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 538471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29916 6) h)
  · exact ⟨6,3,(by norm_num1 : Nat.Prime 51696577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29922 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 478769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29928 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 538723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29932 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2155177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29934 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1616491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29940 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 538939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29946 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 479153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29950 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 3833729)⟩
end Erdos203Work.SmallBound
