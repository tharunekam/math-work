import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026496 (j : Fin 96) (h : (26496+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26496+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26496 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1695809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26502 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26506 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 212057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26508 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 477163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 159079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26514 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 318181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 318229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26520 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 954757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26526 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26530 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 848993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 159199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 159223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26538 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1698497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26544 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 318589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26550 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 424817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26554 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 477991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26556 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 424913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26560 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 478099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26562 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 637513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 159403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26568 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26572 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26574 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 478351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26578 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 212633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26580 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 425297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 106349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 319093)⟩
end Erdos203Work.SmallBound
