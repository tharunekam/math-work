import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050976 (j : Fin 96) (h : (50976+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50976+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 203909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50980 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50982 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 815729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 917767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50988 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 917803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50992 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 305971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51000 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 918019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51004 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 408041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51006 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 816113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51010 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51012 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 816209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51016 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 408137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 612229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 306139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51024 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 204101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 612373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51036 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 816593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 306247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 204173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51046 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1225129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 612589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 306331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51058 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 919063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 306367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51064 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1838341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51066 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 817073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51070 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 612853)⟩
end Erdos203Work.SmallBound
