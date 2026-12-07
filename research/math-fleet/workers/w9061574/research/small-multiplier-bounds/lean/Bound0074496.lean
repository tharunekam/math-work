import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074496 (j : Fin 96) (h : (74496+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74496+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 297989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74500 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 596009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74502 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 298013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74506 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9536897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74508 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 894109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74514 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 894181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74518 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2384609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74520 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1192337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74524 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 894301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74526 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1788649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74530 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1341559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74532 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5366377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74536 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8049997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 298157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74544 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 894541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 894613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74554 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74556 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2684053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74560 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 596489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74562 6) h)
  · exact ⟨10,1,(by norm_num1 : Nat.Prime 229057537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74566 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 596537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74568 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 57268993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 447439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 447451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74580 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 894973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74584 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1342531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 298349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149183)⟩
end Erdos203Work.SmallBound
