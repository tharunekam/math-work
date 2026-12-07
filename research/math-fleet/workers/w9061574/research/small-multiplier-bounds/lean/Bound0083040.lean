import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0083040 (j : Fin 96) (h : (83040+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(83040+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 83040 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1494739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 498271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83046 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 31890049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83050 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13454263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 996637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 498343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83058 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1495063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83062 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1993513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 498391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83068 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1993657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83070 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1495279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83076 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 332309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 996973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83082 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4486483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 498523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 997069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83092 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2658977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 997141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83098 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 664793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83100 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 47866177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83104 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1994521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 498643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83110 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 997333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 498679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83116 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 10638977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 332477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83122 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83124 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1330001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 498787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83134 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1496431)⟩
end Erdos203Work.SmallBound
