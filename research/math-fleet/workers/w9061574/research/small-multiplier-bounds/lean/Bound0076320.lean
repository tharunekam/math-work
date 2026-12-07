import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076320 (j : Fin 96) (h : (76320+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76320+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76320 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 21980449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76324 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1373851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76326 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1373887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 457987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76332 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1831993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76336 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1374067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76338 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1832137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76342 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2442977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76344 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 916141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76348 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 916189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76350 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 916213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76354 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 916261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76356 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 24739669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76360 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 458179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76366 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 24742909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 458239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76374 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 916501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76378 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 611033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76380 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1222097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76384 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 611081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 458323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76390 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76392 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11000593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76396 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1833529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76402 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 916837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 916933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76414 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1833961)⟩
end Erdos203Work.SmallBound
