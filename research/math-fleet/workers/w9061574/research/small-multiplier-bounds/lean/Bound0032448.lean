import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0032448 (j : Fin 96) (h : (32448+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(32448+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 32448 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 778777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32452 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 389437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32454 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 389461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32464 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1038881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32466 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 4675249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32472 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32478 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32488 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1559473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32490 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1169677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32494 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 389941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32496 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3119713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32502 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1170109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32508 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 390109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32514 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 520241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32518 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 780457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32524 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 260201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32532 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 520529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32536 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 780889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32538 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2082497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195259)⟩
end Erdos203Work.SmallBound
