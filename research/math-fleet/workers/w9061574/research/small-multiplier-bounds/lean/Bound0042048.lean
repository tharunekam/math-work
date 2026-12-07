import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0042048 (j : Fin 96) (h : (42048+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(42048+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 42048 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 168197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42054 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 504661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42058 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 757063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42060 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 672977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42064 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 168269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42070 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 168293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42078 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2693057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42082 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1009993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42084 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2693441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42090 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 673457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42102 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 505237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42106 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 336857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42108 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1010617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 505357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42124 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 505501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42126 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2274859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 168533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 252823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 505669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42142 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1348577)⟩
end Erdos203Work.SmallBound
