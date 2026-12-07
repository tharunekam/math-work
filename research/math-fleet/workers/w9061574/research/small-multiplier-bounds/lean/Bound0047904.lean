import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0047904 (j : Fin 96) (h : (47904+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(47904+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 47904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47908 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47910 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 574933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 287491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47916 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 575053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47922 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47926 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 383417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47928 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47932 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6902353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 287611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47938 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1150537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47940 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7766443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47946 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 767153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47950 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 383609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47952 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1150873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47956 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 383657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 575557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47964 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 191861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47968 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 383753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47970 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 767537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 287851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 287863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 287887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47982 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 767729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 863767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47988 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 863803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47992 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47994 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 575941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47998 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 863983)⟩
end Erdos203Work.SmallBound
