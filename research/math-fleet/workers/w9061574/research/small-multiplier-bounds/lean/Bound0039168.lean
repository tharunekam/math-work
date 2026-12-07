import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0039168 (j : Fin 96) (h : (39168+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39168+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 39168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 156677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 235051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39178 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 470149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39180 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 705259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39184 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 235111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 156749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39190 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4232629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 235159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39196 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5644369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39198 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 156797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39202 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1254497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 235231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 705763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39210 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 627377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39214 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 313721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39216 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 941209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 470653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39222 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2118043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39226 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 941449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 470749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39234 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 156941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39238 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 235447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39244 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 313961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 235483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39250 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2826073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39256 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 942169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39262 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 942313)⟩
end Erdos203Work.SmallBound
