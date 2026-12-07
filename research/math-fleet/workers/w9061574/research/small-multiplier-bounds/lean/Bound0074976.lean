import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074976 (j : Fin 96) (h : (74976+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74976+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 299909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74980 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 14396353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 299933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74986 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16197193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74988 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3599473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 449959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 449971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74998 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 599993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75000 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2700037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75006 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1350127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 900157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75018 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1350343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75022 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1800553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75024 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7202401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75028 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 600233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75030 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2701117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75034 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2701261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75036 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 300149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75040 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1350847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 900589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75054 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 300221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75058 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4053187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75064 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75070 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 600569)⟩
end Erdos203Work.SmallBound
