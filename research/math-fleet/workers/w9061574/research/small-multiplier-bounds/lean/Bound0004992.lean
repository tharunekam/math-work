import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004992 (j : Fin 96) (h : (4992+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4992+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4992 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5002 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5008 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 90163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 60133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5020 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 40169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5026 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 482593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5040 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 60493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5044 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 90847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5050 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5056 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 121369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5058 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 273187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 60757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5064 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5068 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 30427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5076 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 81233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 20333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5086 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 40697)⟩
end Erdos203Work.SmallBound
