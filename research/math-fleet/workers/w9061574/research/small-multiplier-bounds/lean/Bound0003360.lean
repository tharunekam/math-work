import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0003360 (j : Fin 96) (h : (3360+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3360+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 3360 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 53777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3364 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 26921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3370 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 60679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3372 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 80953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3376 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 27017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3378 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 81097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 40597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3384 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 216641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3394 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3396 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 183439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3400 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3408 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 61363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3412 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3414 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 61471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3418 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 61543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3420 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 164209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3426 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3430 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3436 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 123733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3442 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 82633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3454 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6911)⟩
end Erdos203Work.SmallBound
