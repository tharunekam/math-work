import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0066048 (j : Fin 96) (h : (66048+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(66048+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 66048 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4227137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 792637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66054 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 264221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 792709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66060 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2378197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66064 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1189171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 264269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 396427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66072 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4228673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66076 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1189387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66078 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1585897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66082 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1585993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66084 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1057361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 793069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 396547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66094 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 19035361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66096 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2379493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66100 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2115233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 396619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66106 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 8461697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 264437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 396679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66114 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1190071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66118 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1190143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66120 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 793453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66124 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3174001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66126 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 25392769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66132 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9523153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66136 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 529097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 793669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66142 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132287)⟩
end Erdos203Work.SmallBound
