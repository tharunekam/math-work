import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0082560 (j : Fin 96) (h : (82560+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82560+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 82560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 990733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82564 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 660521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82566 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5284289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82570 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3963409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82572 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1321169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82576 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 660617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82578 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4459267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82582 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5945977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82588 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 991069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82590 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1321457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 330389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 330413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82606 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4460779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82608 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1486963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82614 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 991381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 991429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82620 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 991453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82626 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 330509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 495799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82636 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 661097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82638 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 330557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82642 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82644 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 991741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82648 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2644769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82650 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13389463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82654 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165311)⟩
end Erdos203Work.SmallBound
