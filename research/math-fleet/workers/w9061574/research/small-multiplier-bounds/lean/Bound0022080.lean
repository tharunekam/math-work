import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0022080 (j : Fin 96) (h : (22080+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(22080+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 22080 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 397459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 132523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 132547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 265117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22096 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 176777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22098 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 88397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 132631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22108 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 397963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 132667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22114 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 176921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22116 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 88469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22120 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 707873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 88493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 132763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22128 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 398323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22132 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22134 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 265621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22138 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22140 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 354257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22144 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 398611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 88589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22150 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 177209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22152 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 531673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22156 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 177257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22158 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 398863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22162 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 265957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 88661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 266029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22170 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 266053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44351)⟩
end Erdos203Work.SmallBound
