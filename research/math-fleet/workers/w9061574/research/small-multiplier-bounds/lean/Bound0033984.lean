import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033984 (j : Fin 96) (h : (33984+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33984+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 203911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 203947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 203971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33996 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1835839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 204007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34006 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 816169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34008 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 816217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34012 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2448937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34014 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1836811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 408229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34020 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3674269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 204151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 204163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34030 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 272249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34036 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1633777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34038 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 408469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34044 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 544721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34050 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 7355017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34056 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1226053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 204367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34062 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2180033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34066 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 272537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34068 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 136277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34074 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1840051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34078 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 817897)⟩
end Erdos203Work.SmallBound
