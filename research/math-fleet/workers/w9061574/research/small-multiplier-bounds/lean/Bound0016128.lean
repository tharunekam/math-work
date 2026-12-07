import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016128 (j : Fin 96) (h : (16128+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16128+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16128 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 193549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16134 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 258161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16138 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 129113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16144 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 193741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16146 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 258353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16150 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16152 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16156 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 290827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16158 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 775633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16168 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 291043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16170 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 258737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16174 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 129401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 194197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16186 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 129497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 194269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 97159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16194 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16198 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 129593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16200 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 194413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16204 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16206 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 291727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 97303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16222 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 2628127)⟩
end Erdos203Work.SmallBound
