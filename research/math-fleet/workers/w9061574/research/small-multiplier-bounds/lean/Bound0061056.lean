import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0061056 (j : Fin 96) (h : (61056+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61056+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 61056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61060 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4396393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61066 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2931217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 732829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61078 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 488633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61080 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1099459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61086 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2199133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61092 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4398697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61096 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1466329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 733189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61108 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61110 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 733333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61126 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2934097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61128 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1467097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61132 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61138 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61140 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6603229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61144 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 489161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 244589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 366907)⟩
end Erdos203Work.SmallBound
