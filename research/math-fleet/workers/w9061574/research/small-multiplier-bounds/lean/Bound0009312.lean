import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009312 (j : Fin 96) (h : (9312+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9312+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9318 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9322 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 223753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9324 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 503551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 111949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9336 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 149393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9340 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 74729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9342 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 149489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9346 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 168247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9352 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 112237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9364 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9366 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 149873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9370 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9388 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 169003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9390 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1014229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9394 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 75161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9400 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9402 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 2407169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 56443)⟩
end Erdos203Work.SmallBound
