import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0017952 (j : Fin 96) (h : (17952+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(17952+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 17952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17956 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 646453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17962 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 574817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17964 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17968 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 323443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17974 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17980 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17988 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 323803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17992 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 431833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18006 6) h)
  · exact ⟨8,2,(by norm_num1 : Nat.Prime 41488129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 216133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18012 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18016 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 864817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18018 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18024 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18028 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 324523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18040 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 324847)⟩
end Erdos203Work.SmallBound
