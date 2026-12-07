import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0034080 (j : Fin 96) (h : (34080+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(34080+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 34080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 204487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34086 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1227133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34090 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1227277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 204583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34098 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34104 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34108 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 204667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34114 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 614071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34116 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 545873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34120 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 614179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34122 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 409477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34126 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1638097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34128 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2184257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34132 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 409597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34138 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34140 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 409693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 204871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34146 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 546353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 409813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34152 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 819673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34156 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 614827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 409909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 204979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34164 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1229941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 410029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34170 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5535703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68351)⟩
end Erdos203Work.SmallBound
