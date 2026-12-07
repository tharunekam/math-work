import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016224 (j : Fin 96) (h : (16224+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16224+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 194749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 97387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16234 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 292231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 97423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16240 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 519713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 97459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16246 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1559713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16254 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 260081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16258 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 130073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16260 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 3122113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16266 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 292807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 195253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16272 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 195277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16276 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1562593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16278 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1041857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16282 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 586189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 65141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 195493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 97771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16296 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 260753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16302 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 65213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 97843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16308 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 195709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 97879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16314 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 195781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16318 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 130553)⟩
end Erdos203Work.SmallBound
