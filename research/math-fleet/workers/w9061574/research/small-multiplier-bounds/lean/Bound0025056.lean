import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0025056 (j : Fin 96) (h : (25056+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(25056+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 25056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25062 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25066 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 451207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25068 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 8122357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25074 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 401201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 300973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25084 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 802721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25090 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 802913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25098 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 451783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25104 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 602521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25108 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 4820929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25110 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 301333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25116 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 100469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25120 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 904357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 100493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25126 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 904573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 100517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25132 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 904789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25134 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 904861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 301669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25144 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 150907)⟩
end Erdos203Work.SmallBound
