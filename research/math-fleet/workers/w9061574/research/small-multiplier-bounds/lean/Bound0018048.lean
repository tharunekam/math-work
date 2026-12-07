import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0018048 (j : Fin 96) (h : (18048+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18048+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 18048 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 866353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18054 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18058 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 325063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18060 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 3467713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18064 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18070 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 144569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18078 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 867793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18084 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 217069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18090 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 868369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18096 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 325747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18100 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 868849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18102 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1158593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18108 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 217309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18112 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1304137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 217429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 108727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18126 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 290033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 72533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 326467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 326503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 217717)⟩
end Erdos203Work.SmallBound
