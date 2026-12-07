import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0071904 (j : Fin 96) (h : (71904+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(71904+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 71904 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 862861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 862909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71910 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1294399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71916 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71920 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 575369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71922 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1150769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71926 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 575417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71928 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1294723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 863197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 431611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71940 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1151057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 431671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71946 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 431707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71956 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1726969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 863509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71962 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1727113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71964 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1151441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71968 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 575753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71970 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1151537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71974 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1295551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 431863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 431887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 287933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71986 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7774597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 863869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71992 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 863917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71994 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1727881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 143999)⟩
end Erdos203Work.SmallBound
