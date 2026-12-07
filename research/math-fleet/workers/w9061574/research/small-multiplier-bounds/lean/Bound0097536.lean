import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0097536 (j : Fin 96) (h : (97536+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(97536+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 97536 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1560593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97540 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1755739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97542 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1170517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 585283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97548 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1755883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97552 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5267863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1170661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1170709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 585367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1756207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1170853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97572 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1561169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97576 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 12489857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97578 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2341897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97582 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2341993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97584 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7026121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97588 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1171069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 585547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97594 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3513421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 585643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97612 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7028137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 585691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97618 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 780953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 585727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97624 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2343001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97626 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2343049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97630 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3124193)⟩
end Erdos203Work.SmallBound
