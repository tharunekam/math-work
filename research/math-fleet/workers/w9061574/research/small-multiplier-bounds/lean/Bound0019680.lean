import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019680 (j : Fin 96) (h : (19680+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19680+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19680 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 354259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19684 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19686 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 708733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19692 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1890529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19696 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 945457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 118219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 236461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19708 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19710 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 315377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19714 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 157721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19716 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 946417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19722 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19726 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 355087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 236749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 118399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19734 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 236869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 236893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 118471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 78989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19752 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 474073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 118543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19758 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1066987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 237157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19764 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 316241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19768 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 632609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19770 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 711757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39551)⟩
end Erdos203Work.SmallBound
