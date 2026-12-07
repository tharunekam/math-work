import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021024 (j : Fin 96) (h : (21024+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21024+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 126151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21028 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 378523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21030 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 378559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 126223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21040 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21042 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 336689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21046 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 505129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 252589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21052 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 757909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21054 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 252709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21060 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 336977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21064 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21066 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 379207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21070 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 674273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21072 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 252877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21076 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 168617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 126499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21084 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 337361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 126547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21094 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 168761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21096 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21100 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 759637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21102 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 759709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 379927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21112 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 126691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42239)⟩
end Erdos203Work.SmallBound
