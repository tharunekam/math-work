import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060960 (j : Fin 96) (h : (60960+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60960+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60960 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4389193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60966 6) h)
  · exact ⟨1,6,(by norm_num1 : Nat.Prime 88889887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60970 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 487769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 365839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60976 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2926897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 243917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60984 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 731821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 731869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 731893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60994 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7807361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60996 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 243989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61000 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 488009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61006 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 488057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61008 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6588973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61012 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61014 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 732181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61026 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61030 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 488249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1098667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61038 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61044 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 732541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61054 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 488441)⟩
end Erdos203Work.SmallBound
