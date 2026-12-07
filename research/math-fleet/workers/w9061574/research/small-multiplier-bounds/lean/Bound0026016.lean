import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026016 (j : Fin 96) (h : (26016+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26016+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26016 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1404919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 156127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 156139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26026 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 208217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26028 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 312349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26034 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1249681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26038 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 312469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26040 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 468739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26044 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1875241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26046 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 625129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26050 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 156319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26056 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 208457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 312709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26064 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 938341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26068 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 208553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26070 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 469279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26074 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 469351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26076 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 104309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26082 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 938989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26086 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 208697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26088 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1669697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26092 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 939349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 104381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26098 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 626377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26100 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 417617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 156631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26106 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 939853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52223)⟩
end Erdos203Work.SmallBound
