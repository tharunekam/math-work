import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0059520 (j : Fin 96) (h : (59520+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(59520+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 59520 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1071379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59524 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1071451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59526 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59530 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 476249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 357199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59536 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7620737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59544 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59550 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1071919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59554 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1071991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59560 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2858929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59562 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2144269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59566 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1429609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59568 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 11437249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59572 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1906337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59574 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1429801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59580 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 953297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59584 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 476681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59586 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1430089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 357583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59598 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 238397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 357619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59604 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 953681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59608 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1430617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 357667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59614 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 476921)⟩
end Erdos203Work.SmallBound
