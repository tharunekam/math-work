import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0082944 (j : Fin 96) (h : (82944+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82944+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 82944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 331781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82948 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4479247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82950 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1327217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82954 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 995461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82956 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1990969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1493299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82962 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1327409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82966 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 663737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82968 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3982513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82972 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 497851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82978 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1493623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82980 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1493659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82984 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 663881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82986 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1327793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82990 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82992 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 331973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82996 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 663977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 331997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83002 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1992073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83004 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8964541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 996109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83010 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5976793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83016 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 332069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83020 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83022 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13449727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 498163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 332117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83032 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5978377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83034 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1992841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83038 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1992937)⟩
end Erdos203Work.SmallBound
