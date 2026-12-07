import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0049056 (j : Fin 96) (h : (49056+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49056+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 49056 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 784913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49062 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1177513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 294403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49068 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 196277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 294439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49074 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1177801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49078 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 588949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49080 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2355889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49084 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 589021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 294523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49090 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 883639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49092 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 47718397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49096 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2651239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 589189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49104 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1178521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49108 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 883963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49110 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 785777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49114 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1571681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 294703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49120 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 392969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49122 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1178953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49126 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 393017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49128 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3144257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 294799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 196541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49138 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1179337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49140 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5307229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49144 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 393161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49146 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1769293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49150 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 393209)⟩
end Erdos203Work.SmallBound
