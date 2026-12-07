import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0080640 (j : Fin 96) (h : (80640+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(80640+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 80640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 967693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80644 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1935481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80650 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80656 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 645257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80658 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5162177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80662 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11615473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 483991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80674 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 968101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80682 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 968197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80688 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80698 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 968389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80704 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80710 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2582753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 968557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 484339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80728 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80730 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3875089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161471)⟩
end Erdos203Work.SmallBound
