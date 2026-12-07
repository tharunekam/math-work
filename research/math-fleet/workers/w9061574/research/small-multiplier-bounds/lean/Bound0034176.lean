import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0034176 (j : Fin 96) (h : (34176+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(34176+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 34176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34180 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 410173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34182 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34186 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 615367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34188 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 615403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 410317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 205171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34198 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34200 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 410413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34204 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 273641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34206 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 820969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 205267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34212 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 821113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34216 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 615907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 410629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34222 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34224 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 410701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 410749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34230 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3286177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34234 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 273881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34240 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34242 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 205483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34248 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2465929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34254 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1233181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34258 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1096289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34260 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 22201129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 205603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68543)⟩
end Erdos203Work.SmallBound
