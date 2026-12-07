import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064032 (j : Fin 96) (h : (64032+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64032+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1152667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64038 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9221617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64050 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 768613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64062 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1025009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64068 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3075313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64084 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1153531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64086 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 769117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64096 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6153313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64098 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3076753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64104 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 769261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64108 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 769309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64110 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6154657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64116 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64120 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 769453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64126 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 513017)⟩
end Erdos203Work.SmallBound
