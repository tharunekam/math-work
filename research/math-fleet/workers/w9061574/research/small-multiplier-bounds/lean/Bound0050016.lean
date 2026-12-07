import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050016 (j : Fin 96) (h : (50016+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50016+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 900307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50020 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50022 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1800829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 200117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50032 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3602377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50034 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 600421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50038 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 400313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50044 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1601441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50046 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3203009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50050 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 200237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50062 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1201513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50064 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 901171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50068 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 25635329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 600973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50086 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 901567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50088 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 200357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50092 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1803349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 200381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 601189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50100 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 801617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50106 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1202569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 300667)⟩
end Erdos203Work.SmallBound
