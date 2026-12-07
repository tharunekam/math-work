import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0039744 (j : Fin 96) (h : (39744+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39744+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 39744 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 158981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 476989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 477013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 238531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39756 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1431253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39760 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 715699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39762 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2544833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39766 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 318137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 477229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 238639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39774 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6443551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39780 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1909489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39784 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 318281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 238723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 238747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 238759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39796 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 318377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 716383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39802 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 477637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39804 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 716491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39808 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 318473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39810 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 17198353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39816 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 637073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39820 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 318569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 159293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39826 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1911697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39828 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 25809193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39832 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 955993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39834 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 12906541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39838 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 318713)⟩
end Erdos203Work.SmallBound
