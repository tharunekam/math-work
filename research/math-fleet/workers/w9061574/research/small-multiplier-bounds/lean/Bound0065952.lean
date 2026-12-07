import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0065952 (j : Fin 96) (h : (65952+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(65952+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 65952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65956 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1187227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65958 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 12664129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65964 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1583161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65970 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1187479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 263909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 263933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65986 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 527897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 263957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 395971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65998 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 527993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66000 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 19008289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 396031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 264029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66010 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2112353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66012 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 264053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 396103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 792229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66024 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 264101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66030 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1188559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1188667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 396247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 396259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66046 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2377693)⟩
end Erdos203Work.SmallBound
