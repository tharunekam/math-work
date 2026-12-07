import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0013056 (j : Fin 96) (h : (13056+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(13056+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 13056 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 705079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 52253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13066 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 104537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 235243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 52301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13078 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 313897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13086 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 209393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13090 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13092 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 314233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 157189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13102 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 419297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13104 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 235891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13108 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 707887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13110 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 471997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13116 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 236107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13120 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 419873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13122 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 157477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13126 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 236287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 52517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13132 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 52541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 157669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13140 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 210257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13144 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 315481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13146 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 315529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 157813)⟩
end Erdos203Work.SmallBound
