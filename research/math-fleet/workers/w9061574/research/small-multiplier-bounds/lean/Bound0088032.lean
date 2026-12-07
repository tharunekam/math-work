import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088032 (j : Fin 96) (h : (88032+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88032+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88038 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1056469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88048 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 704393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88050 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1056613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88054 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 704441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88056 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88062 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2113513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1056829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88072 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2113753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88086 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1057093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88096 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 704777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88098 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14272039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88104 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88108 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1585963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88116 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8459233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528763)⟩
end Erdos203Work.SmallBound
