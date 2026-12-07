import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0078432 (j : Fin 96) (h : (78432+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(78432+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 78432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78436 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11294929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78438 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1411903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78444 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1412011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78450 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5648473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78456 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78460 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 10043009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78462 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78466 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3766417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78468 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1883257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78472 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2511137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78474 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 941701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78478 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3766993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78496 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1412947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78498 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78502 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78510 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3768529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 471091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78516 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1884409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78520 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2512673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 471139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78526 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 628217)⟩
end Erdos203Work.SmallBound
