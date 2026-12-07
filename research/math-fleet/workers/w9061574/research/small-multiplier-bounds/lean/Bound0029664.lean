import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0029664 (j : Fin 96) (h : (29664+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(29664+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 29664 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29668 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 534043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29670 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 474737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29674 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 356173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29682 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 356197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29686 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 534367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29688 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29694 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 534511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 178207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29704 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 178231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29706 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1604179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29710 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 237689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29712 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2139337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29716 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 237737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29718 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 534943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29722 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 356749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29730 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 475697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29736 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 475793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 178447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29746 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 237977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 356989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29752 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 714073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 178531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 357109)⟩
end Erdos203Work.SmallBound
