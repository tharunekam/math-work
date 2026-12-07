import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0008544 (j : Fin 96) (h : (8544+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(8544+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 8544 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 205081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 51307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8554 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 153991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 51343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8562 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8566 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 822433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 102829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 51439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 51487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 51511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8586 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 137393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8592 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 206233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8596 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 68777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8598 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 550337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8602 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8604 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8608 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 275489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 103333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8616 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8620 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 310357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 206953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8626 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 414097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 103549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8632 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 276257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8634 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 207241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 103669)⟩
end Erdos203Work.SmallBound
