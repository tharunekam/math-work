import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016032 (j : Fin 96) (h : (16032+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16032+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16038 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16044 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 256721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16050 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 192613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16056 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 867079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16060 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 128489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 192757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16066 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 771217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 289243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16072 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 192877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16084 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 386041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16086 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 579133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16090 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16096 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 386329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 193189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16102 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 869563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16104 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 193261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16108 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 128873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16114 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 193381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16120 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 128969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96763)⟩
end Erdos203Work.SmallBound
