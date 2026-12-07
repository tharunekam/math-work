import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033120 (j : Fin 96) (h : (33120+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33120+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33120 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 596179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33124 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 596251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33126 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3180193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33130 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1192717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 132533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 596503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33144 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 596611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33148 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 265193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33150 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2386873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33154 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 265241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33162 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 530609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33166 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 265337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 398029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33174 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 132701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33178 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33180 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 530897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33184 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1592881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 132749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33192 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 796633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33196 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3186913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33198 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 796777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33202 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1062497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33204 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 531281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 398509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 199267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33214 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66431)⟩
end Erdos203Work.SmallBound
