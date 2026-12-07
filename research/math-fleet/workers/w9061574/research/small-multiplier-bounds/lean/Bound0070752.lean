import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0070752 (j : Fin 96) (h : (70752+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70752+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 70752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70756 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 566057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1273663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70762 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1698313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70764 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1273771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 849253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70776 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2547973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 283133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70786 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2548333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70788 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3397873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 283181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70798 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 566393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70800 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 15293017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70804 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 566441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70812 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1133009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 283277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 424939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70824 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1274851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70828 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 566633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70830 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 849973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1275067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 850093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 425059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 425083)⟩
end Erdos203Work.SmallBound
