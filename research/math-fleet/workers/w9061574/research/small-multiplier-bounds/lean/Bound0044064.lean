import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0044064 (j : Fin 96) (h : (44064+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(44064+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 44064 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44068 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1057657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44070 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 705137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44074 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 352601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44086 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4232353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44088 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44094 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 705521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44098 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1058377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 529213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 529357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44116 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1058809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44118 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2823617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44124 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 706001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44140 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 529693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44142 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44146 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2119057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 176597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 264931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44158 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1413089)⟩
end Erdos203Work.SmallBound
