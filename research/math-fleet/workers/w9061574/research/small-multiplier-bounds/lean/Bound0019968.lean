import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019968 (j : Fin 96) (h : (19968+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19968+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19968 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 5751073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19978 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 159833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19980 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3236923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19990 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19992 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20002 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 2880433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 80021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20008 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 160073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20020 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 160169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20022 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 480553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20028 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 240349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 80141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20038 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 160313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20044 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 641441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20046 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20050 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 160409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 120319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20056 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 962737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20058 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 481417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 40127)⟩
end Erdos203Work.SmallBound
