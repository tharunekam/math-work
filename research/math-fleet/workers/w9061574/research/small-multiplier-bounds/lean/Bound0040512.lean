import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040512 (j : Fin 96) (h : (40512+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40512+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40516 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 972409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40518 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 11669473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40522 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40524 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 729451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 486349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40530 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 729559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40534 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40536 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 10377473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 243259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40546 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 973129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 486589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40552 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 486637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 243367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40570 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 17526673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40572 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40576 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 324617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 486949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40582 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1460989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 487021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40588 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 730603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 487093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40594 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1299041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 243643)⟩
end Erdos203Work.SmallBound
