import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036960 (j : Fin 96) (h : (36960+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36960+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 443533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36964 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1774321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36966 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1996219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36972 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1996543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36976 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 887449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36978 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 443749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36982 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5325553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36984 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 887641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 443869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 443893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36994 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 295961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36996 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 665947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 444109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37012 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37014 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37018 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 888457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37030 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 296249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 666667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37038 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37042 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 444517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37044 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 666811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37050 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3556897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37054 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 296441)⟩
end Erdos203Work.SmallBound
