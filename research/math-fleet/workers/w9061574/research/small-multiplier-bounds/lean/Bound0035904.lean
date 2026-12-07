import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0035904 (j : Fin 96) (h : (35904+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(35904+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 35904 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 430861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 430909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35910 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3878389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35914 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 287321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35916 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35920 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35922 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 431077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 215563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35928 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 862297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35934 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 646831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35940 6) h)
  · exact ⟨9,1,(by norm_num1 : Nat.Prime 55205377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35944 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 647011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35946 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 575153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35950 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2588473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35956 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1294453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35958 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 647263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35962 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 11652013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 431581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35968 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1726513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 215827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 215851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35980 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 215899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35986 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 863689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 431869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35992 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71999)⟩
end Erdos203Work.SmallBound
