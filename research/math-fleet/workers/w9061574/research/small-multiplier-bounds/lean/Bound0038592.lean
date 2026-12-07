import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038592 (j : Fin 96) (h : (38592+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38592+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38596 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 694747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 463189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 463237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 231631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38608 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 926617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38610 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 617777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38614 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6255631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38616 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 617873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38622 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38626 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 927049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 463549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38634 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 618161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 463693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38644 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38650 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 695719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 231943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38658 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6262759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38662 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1237217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38664 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 927961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38670 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 696079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38674 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38676 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 618833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 464173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38686 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1392733)⟩
end Erdos203Work.SmallBound
