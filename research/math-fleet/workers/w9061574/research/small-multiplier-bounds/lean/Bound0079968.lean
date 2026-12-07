import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079968 (j : Fin 96) (h : (79968+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79968+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79968 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1439443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 479839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79978 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 639833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79980 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 959773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79984 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8638381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79986 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1919689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79990 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5759353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79992 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79996 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1439947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79998 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4319947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80004 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2880181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80010 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 23043169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80016 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4320919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80020 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1440379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80022 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4321243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80026 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 38893123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80028 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3841393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80032 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11524753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 320141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80040 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 960493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80044 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1440847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80050 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2561633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 320213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 320237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80062 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480379)⟩
end Erdos203Work.SmallBound
