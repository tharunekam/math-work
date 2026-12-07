import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038496 (j : Fin 96) (h : (38496+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38496+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38496 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 923929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 231019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38506 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 693127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38508 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 462109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 231079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38518 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 308153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38520 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1386757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38524 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 924601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38526 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 616433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38530 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 308249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38532 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 616529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 231223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38542 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 925033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38544 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 462589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38550 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2775673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 231331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 231367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 231379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38566 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 308537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38568 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38572 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5554513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38574 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 462901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38578 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2083267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38580 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2777833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38586 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 694567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 231547)⟩
end Erdos203Work.SmallBound
