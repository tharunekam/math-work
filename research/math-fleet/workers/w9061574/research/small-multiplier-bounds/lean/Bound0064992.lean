import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064992 (j : Fin 96) (h : (64992+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64992+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64992 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4159553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64996 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2339893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64998 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4159937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65002 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 780037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65004 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 780061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65008 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 520073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65014 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1170271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65016 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1560409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65020 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65022 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3511243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65026 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1170487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65028 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1170523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65040 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1040657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65044 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 520361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 260189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 260213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65058 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 10539559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1171243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65070 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 780853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65074 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1561801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 390499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65086 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1562089)⟩
end Erdos203Work.SmallBound
