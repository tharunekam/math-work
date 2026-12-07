import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0085824 (j : Fin 96) (h : (85824+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(85824+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 85824 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1373201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85828 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85830 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4119889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1545067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85840 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 686729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85842 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85846 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8241313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85848 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4635847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85854 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1545391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85860 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1373777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 515191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85866 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1373873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 515227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85872 6) h)
  · exact ⟨10,0,(by norm_num1 : Nat.Prime 87933953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85876 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 687017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85878 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85882 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2748257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 515311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85888 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1546003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85890 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1374257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 515371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85902 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2061673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85906 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1546327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85908 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4123633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 343661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85918 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2062057)⟩
end Erdos203Work.SmallBound
