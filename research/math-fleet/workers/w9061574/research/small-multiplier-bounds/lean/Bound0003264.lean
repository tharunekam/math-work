import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0003264 (j : Fin 96) (h : (3264+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3264+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 3264 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 39181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3268 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 26153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3270 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 117757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3274 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3286 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 26297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3288 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 473617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3294 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 39541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3298 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3300 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 52817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3304 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 105761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3312 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 178903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3316 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 59707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 39829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3322 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 39877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3324 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 39901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3330 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 1438993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3342 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 80233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3346 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 26777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3352 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 40237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3354 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6719)⟩
end Erdos203Work.SmallBound
