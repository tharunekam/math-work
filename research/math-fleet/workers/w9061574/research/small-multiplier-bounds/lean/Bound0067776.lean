import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067776 (j : Fin 96) (h : (67776+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67776+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67776 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 271109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67780 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3253489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67786 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3253777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1220203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67792 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1627033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 271181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67798 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67804 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 542441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67806 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2441053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67812 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 271253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67816 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 542537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 271277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67822 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 406951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67828 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2170529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67830 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 10988623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67848 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4885129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67854 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1085681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67860 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1221499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67864 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 407203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135743)⟩
end Erdos203Work.SmallBound
