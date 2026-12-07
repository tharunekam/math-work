import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0078816 (j : Fin 96) (h : (78816+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(78816+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 78816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 315269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78820 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2837557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 472939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 472963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78828 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 945949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78834 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 946021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 946093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78844 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2523041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 315389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78850 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3784849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78852 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1261649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78856 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1419427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 315437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1892713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78864 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 315461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78868 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 473227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78874 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4259251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78876 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1893049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 473287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78882 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1893193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1419967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 946669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 946717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78894 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 946741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78898 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78900 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 17042617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78904 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 946861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 473443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157823)⟩
end Erdos203Work.SmallBound
