import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0080928 (j : Fin 96) (h : (80928+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(80928+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 80928 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 323717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 971197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80934 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1942441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 485647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 485671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80946 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 323789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80950 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 647609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80952 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1942873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80956 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11657809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 323837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80962 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4372003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80964 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1457371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80968 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 647753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 485827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80974 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1457551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80976 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2915173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80980 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2915317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 323933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 485923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 323957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 485959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80994 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4373731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81000 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1458019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 972133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81012 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 324053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 972229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486139)⟩
end Erdos203Work.SmallBound
