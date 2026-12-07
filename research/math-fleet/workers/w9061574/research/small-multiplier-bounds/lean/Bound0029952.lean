import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0029952 (j : Fin 96) (h : (29952+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(29952+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 29952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 119813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 359509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29962 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 359581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29968 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 239753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29974 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29976 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1079173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29980 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 239849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 179923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 359869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29992 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 719833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 119981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30004 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 240041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30010 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 240089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30012 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 480209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 540307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30018 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 120077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30022 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 360277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30024 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1080901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30028 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 720697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30030 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 540559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30036 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2883553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30040 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 180259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30046 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 721129)⟩
end Erdos203Work.SmallBound
