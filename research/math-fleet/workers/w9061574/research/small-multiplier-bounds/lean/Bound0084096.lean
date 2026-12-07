import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084096 (j : Fin 96) (h : (84096+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84096+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84096 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4036657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 504607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 504619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1513927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 336437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84112 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84114 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2018761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84118 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 672953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 504727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84124 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1009501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84126 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9085717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 336533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84136 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2019289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1009669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84142 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2692577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 504871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84148 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 673193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84150 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1514719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84154 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 673241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 504943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84162 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 336653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84166 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 10773377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84168 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13635379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84178 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2693729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84180 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1515259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84184 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 505123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84190 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 673529)⟩
end Erdos203Work.SmallBound
