import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000480 (j : Fin 96) (h : (480+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(480+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 490 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 492 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 496 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 23857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 498 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 3019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 504 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 8081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 3067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 514 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 520 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 16673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 6277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 3163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 528 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 12697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 532 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 6397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 538 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 6469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 540 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 9739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 544 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 546 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 8753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 3343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 558 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 562 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 13513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 3391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 6829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 570 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 9137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1151)⟩
end Erdos203Work.SmallBound
