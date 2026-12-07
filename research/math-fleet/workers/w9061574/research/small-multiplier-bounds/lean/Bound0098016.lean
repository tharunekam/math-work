import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098016 (j : Fin 96) (h : (98016+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98016+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98016 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98020 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98022 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1176277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98026 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1764487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98028 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7058089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 588199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98034 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1176421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98038 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 784313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98040 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1568657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98044 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1764811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98046 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2353129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98050 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 784409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98056 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 784457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1176709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98062 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15886207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98064 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98068 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98070 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9414817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98074 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2353801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 588463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98080 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 784649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 392333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98086 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 784697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98088 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2354137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98092 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 588571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98098 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 14126257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98100 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9417697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 588631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98106 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 75346177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 588667)⟩
end Erdos203Work.SmallBound
