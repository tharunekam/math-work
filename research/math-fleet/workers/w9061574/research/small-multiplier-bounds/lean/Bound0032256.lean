import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0032256 (j : Fin 96) (h : (32256+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(32256+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 32256 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 580627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32260 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1161397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32262 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 516209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 193603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32268 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 580843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32272 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1161829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32274 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 774601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32278 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 258233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32280 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1549489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32284 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1162261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 193723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32290 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 258329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32292 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 516689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32296 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1550257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32298 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32302 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 775273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32308 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 775417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32310 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 516977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 193891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32316 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 517073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32320 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 258569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32322 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32326 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 258617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32328 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1551793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32338 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32340 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 517457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32344 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32350 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 258809)⟩
end Erdos203Work.SmallBound
