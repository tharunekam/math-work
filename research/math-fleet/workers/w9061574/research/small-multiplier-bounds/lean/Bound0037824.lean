import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0037824 (j : Fin 96) (h : (37824+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(37824+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 37824 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2420801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37828 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37830 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 680959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 227011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37836 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 605393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37840 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37842 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 908233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37846 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2043739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 151397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 227131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37858 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 302873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 227167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37864 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37866 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 605873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37872 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 908953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37876 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 681787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37878 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 151517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37884 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 681931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37888 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4092013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37890 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1818769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 227371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37896 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 682147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 227407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 227419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37906 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 303257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37908 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 151637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37912 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2047303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37914 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 682471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37918 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2047627)⟩
end Erdos203Work.SmallBound
