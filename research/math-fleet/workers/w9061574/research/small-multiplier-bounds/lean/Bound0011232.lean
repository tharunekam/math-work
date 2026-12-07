import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0011232 (j : Fin 96) (h : (11232+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(11232+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 11232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11236 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 89897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11238 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 719297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11242 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 134917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11244 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 539761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11248 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 134989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11250 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 202519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11254 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11256 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 202627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11262 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11266 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1622449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11272 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 135277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11274 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 135349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11280 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 180497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11290 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 361313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11298 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11304 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 135661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 67891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11316 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 543217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11322 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11326 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 90617)⟩
end Erdos203Work.SmallBound
