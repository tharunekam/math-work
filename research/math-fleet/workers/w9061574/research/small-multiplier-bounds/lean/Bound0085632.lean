import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0085632 (j : Fin 96) (h : (85632+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(85632+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 85632 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1027597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85636 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9248797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85638 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1541503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1027717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85648 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85650 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4111249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85654 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1541791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85660 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1541899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 342653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85666 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 685337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1028029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85672 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6168457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 514051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85678 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1028149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85680 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1542259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1028221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 514123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85692 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1028317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85696 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4627639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85698 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1028389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 514219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 342821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85708 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1028509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85710 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 16456513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85714 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1028581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 342869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85720 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 16458433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85722 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1371569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85726 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 18517033)⟩
end Erdos203Work.SmallBound
