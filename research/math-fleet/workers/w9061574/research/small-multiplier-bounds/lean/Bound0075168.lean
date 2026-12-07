import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0075168 (j : Fin 96) (h : (75168+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(75168+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 75168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 902029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75178 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1353223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75180 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1353259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75184 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8119981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 300749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 902389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 300821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1353763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75210 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3610129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75214 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 300869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 902653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 300893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75226 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3610897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75228 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1805497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75232 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1805593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75238 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1354303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75240 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7223137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75244 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 601961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75246 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1203953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 301013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75256 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 602057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75258 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 903109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 451579)⟩
end Erdos203Work.SmallBound
