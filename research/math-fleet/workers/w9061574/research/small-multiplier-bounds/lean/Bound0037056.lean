import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0037056 (j : Fin 96) (h : (37056+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(37056+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 37056 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37062 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 667243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37072 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 444877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37080 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 593297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37086 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 9494273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37090 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 296729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37092 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1335349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37096 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4006477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37098 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 890377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37104 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 445261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37108 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37110 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 593777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37116 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37120 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 296969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37122 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 445477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37126 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 891049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 148517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37134 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 594161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37138 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 74279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37140 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 668539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37144 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 297161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 222883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37150 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 668719)⟩
end Erdos203Work.SmallBound
