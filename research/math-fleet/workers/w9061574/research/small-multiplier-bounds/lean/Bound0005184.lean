import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0005184 (j : Fin 96) (h : (5184+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(5184+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 5184 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 279991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5188 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 41513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 31147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5194 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5200 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 41609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 31219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5206 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 562357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 93763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5212 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5214 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 62581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5218 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 167009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 31327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5224 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 41801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5226 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 1129033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5230 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5232 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 188389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5236 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 41897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5238 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 62869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5248 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5250 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 84017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 31531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 31543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 31567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5262 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 1136809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5266 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 189613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5268 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 126457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5272 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 63277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5274 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10559)⟩
end Erdos203Work.SmallBound
