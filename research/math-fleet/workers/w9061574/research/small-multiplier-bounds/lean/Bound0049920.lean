import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0049920 (j : Fin 96) (h : (49920+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49920+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 49920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49924 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 399401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49926 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1797373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49930 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1597793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49932 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 798929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49938 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1198537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49942 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2696923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49948 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 6393473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 599413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49960 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 199853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49966 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1798813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49968 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 199877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49972 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1599137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49974 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 599701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49978 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2698867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49980 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 899659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49986 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1199689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49990 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5399029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49992 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1199833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49998 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3599929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50002 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1600097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50004 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 900091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50010 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1800397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50014 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1200361)⟩
end Erdos203Work.SmallBound
