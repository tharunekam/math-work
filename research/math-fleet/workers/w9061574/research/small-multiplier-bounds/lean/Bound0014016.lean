import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014016 (j : Fin 96) (h : (14016+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14016+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14016 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 672817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14022 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 56093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14028 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 4040353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14038 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 449249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14044 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 112361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14046 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 505693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14056 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 337369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 56237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14062 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 506269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 253243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14070 6) h)
  · exact ⟨4,4,(by norm_num1 : Nat.Prime 18236017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 56333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 169069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14094 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 507421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14098 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 761347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14100 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 253819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14106 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 761779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14110 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 253999)⟩
end Erdos203Work.SmallBound
