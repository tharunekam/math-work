import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0046080 (j : Fin 96) (h : (46080+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46080+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 46080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46084 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1474721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46086 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2488699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46090 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 368729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46092 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1106233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46096 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2212657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46098 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2212753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46102 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1475297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46104 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2489671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46108 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46110 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1659997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46114 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1106761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46116 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 737873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 184517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46132 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 39858913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46134 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2214481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 830503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46144 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1476641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 276919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46156 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 830827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46158 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2492587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46162 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1107913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 553981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46168 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 369353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46170 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 19945873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277051)⟩
end Erdos203Work.SmallBound
