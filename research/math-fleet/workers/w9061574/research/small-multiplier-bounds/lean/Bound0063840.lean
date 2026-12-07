import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0063840 (j : Fin 96) (h : (63840+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(63840+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 63840 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1021457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63852 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 255413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63858 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4597849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63862 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63864 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3065521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63868 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63870 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 766453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63874 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 511001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63876 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1022033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63882 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1022129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63886 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2299933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63888 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9200017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63892 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2044577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63898 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 511193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 766813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63904 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 766861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63906 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1022513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63910 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 511289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63912 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 255653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63916 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 511337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63918 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 767029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63922 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1534153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63924 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 767101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383611)⟩
end Erdos203Work.SmallBound
