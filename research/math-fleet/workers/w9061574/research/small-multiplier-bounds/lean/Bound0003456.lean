import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0003456 (j : Fin 96) (h : (3456+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3456+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 3456 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3460 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 27689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3462 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 124669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3466 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 27737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3474 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3486 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 55793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3490 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 20983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3498 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3514 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 42181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3516 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 126613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 42349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3532 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 42397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3544 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 85081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 21283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7103)⟩
end Erdos203Work.SmallBound
