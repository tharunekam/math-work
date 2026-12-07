import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086016 (j : Fin 96) (h : (86016+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86016+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86016 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1548307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 516127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86022 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4645243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 516163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 516199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86034 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3097261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 516247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86044 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1032541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86050 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1032613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86056 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2065369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 516391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86068 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4131313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86070 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1032853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86074 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1032901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86076 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5508929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86080 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1549459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 516499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86086 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 688697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1033069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86092 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6198697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86094 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8265121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86098 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86100 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6199273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86104 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2066521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86106 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 344429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172223)⟩
end Erdos203Work.SmallBound
