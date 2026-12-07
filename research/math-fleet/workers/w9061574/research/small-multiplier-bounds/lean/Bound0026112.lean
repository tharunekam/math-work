import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026112 (j : Fin 96) (h : (26112+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26112+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 156679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 156703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26118 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 8462557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26122 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 313477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26124 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 470251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26130 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 470359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26134 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 4233871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 104549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26140 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 470539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 313717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26146 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 470647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 104597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26152 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 627673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26154 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 470791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 313909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 156967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 313981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26166 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 471007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26170 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1256209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 104693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26176 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 471187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 104717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26182 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 4241647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26184 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 418961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26188 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26190 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 419057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26194 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 104789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157243)⟩
end Erdos203Work.SmallBound
