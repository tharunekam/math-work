import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0073632 (j : Fin 96) (h : (73632+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73632+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 73632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 441799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73636 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2650933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73638 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3534673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73642 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11930167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73644 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3976831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73648 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 441907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73654 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73656 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73660 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 589289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73662 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1178609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 884029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73674 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1326151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73678 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5304889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73680 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1178897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73684 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 589481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73686 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1178993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73696 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3979639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73698 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4716737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73702 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 884437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73708 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73710 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7960789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73722 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 442363)⟩
end Erdos203Work.SmallBound
