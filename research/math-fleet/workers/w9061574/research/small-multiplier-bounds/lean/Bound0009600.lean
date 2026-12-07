import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009600 (j : Fin 96) (h : (9600+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9600+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9600 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 345637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9606 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 345853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9616 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 923233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 115429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9622 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 346429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9634 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 77081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9636 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 231289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 173647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9648 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 173683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9652 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 115837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9654 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 115861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9658 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9660 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 115933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 57991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 38693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9676 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 77417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9678 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 696889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19391)⟩
end Erdos203Work.SmallBound
