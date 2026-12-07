import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0078048 (j : Fin 96) (h : (78048+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(78048+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 78048 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 468319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78054 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1248881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78058 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78060 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1248977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78064 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78070 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2498273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 468439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 468463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78078 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 14991169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 468499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78084 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1249361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78088 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8433613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78090 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16867657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78094 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2499041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78096 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7497313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78100 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 624809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1405927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78108 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 14996929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78112 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 468691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 937429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78120 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2812357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78124 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 937501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78130 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2812717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78132 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4219183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78136 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3750577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78138 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1875337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 468859)⟩
end Erdos203Work.SmallBound
