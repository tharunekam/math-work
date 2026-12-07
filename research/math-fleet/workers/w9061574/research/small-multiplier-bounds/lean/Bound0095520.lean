import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0095520 (j : Fin 96) (h : (95520+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95520+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 95520 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6877513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95524 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1719451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 573163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95530 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 764249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95532 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1528529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95536 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1719667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95538 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6114497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95542 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3057377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95544 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3439621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95550 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1719919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1146661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 382229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95562 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 382253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95566 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3440413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1146829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95572 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1146877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 573451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95578 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3058529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 573487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 573511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 573523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95590 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1720639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 382373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95596 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 36709249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1147189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95602 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3441709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95604 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5162671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95608 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10325773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95610 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1529777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191231)⟩
end Erdos203Work.SmallBound
