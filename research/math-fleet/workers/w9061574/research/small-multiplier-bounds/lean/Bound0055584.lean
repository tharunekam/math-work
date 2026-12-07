import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055584 (j : Fin 96) (h : (55584+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55584+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 667021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55588 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 444713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55590 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1000639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55600 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2668849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55602 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2001709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55606 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1334569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55612 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55618 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 444953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55620 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 889937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55624 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 445001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55626 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3003859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55636 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 445097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55638 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55642 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1780577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 333871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55648 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1001683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55650 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9015463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55654 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 667861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55656 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2003653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55662 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 890609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55666 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1336009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 668029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55674 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1002151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55678 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 445433)⟩
end Erdos203Work.SmallBound
