import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0071808 (j : Fin 96) (h : (71808+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(71808+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 71808 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71814 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 861829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71820 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 861853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71826 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1149233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 430987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71832 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71836 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3879199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71838 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3448273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71844 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1149521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 431107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71856 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2586853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71860 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1293499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1724713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 431203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1724857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71872 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2299937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71874 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71878 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 575033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 431287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 431311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71890 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 575129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71892 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4601153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71896 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 575177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143807)⟩
end Erdos203Work.SmallBound
