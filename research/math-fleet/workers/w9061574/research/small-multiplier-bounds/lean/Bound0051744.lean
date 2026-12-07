import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0051744 (j : Fin 96) (h : (51744+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(51744+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 51744 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7451281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51748 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2483953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51754 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51762 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 828209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51766 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1863613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51768 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1242457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51772 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4970209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51774 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 621301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51778 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2485393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51780 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1864117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51786 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1242889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51792 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1864549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51796 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1243129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 310867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51814 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 414521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51826 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 932887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51828 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 932923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 621997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51838 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1658849)⟩
end Erdos203Work.SmallBound
