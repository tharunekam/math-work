import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084960 (j : Fin 96) (h : (84960+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84960+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 509767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84964 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2039161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84966 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4588219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84972 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2039353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 509863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84978 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4078993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84982 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3059389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 509911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84988 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4589407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 509947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84996 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1529947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85002 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1020037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85006 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8160673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85008 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 340037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85012 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85014 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 340061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85018 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1530343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85024 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1020301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85026 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4591459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85030 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85036 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 680297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1530703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85042 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1020517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 510271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85050 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3061837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170111)⟩
end Erdos203Work.SmallBound
