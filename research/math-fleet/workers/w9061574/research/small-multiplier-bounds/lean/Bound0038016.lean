import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038016 (j : Fin 96) (h : (38016+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38016+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 228103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 228127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38022 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38026 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 304217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38028 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 456349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 228199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 228211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38038 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38040 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1825969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38044 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38050 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38056 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 304457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38058 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 685063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38062 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 913513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38064 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2055511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38068 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 304553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 228427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 228451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38076 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 609233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38082 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5483953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 228523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38088 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1828273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 228559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 457189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 457213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38104 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 914521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38106 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 152429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38110 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 457333)⟩
end Erdos203Work.SmallBound
