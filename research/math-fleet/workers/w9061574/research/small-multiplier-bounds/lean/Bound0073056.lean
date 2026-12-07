import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0073056 (j : Fin 96) (h : (73056+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73056+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 73056 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3945079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73060 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2630197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73062 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1169009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73066 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7891237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1315243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 438439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73078 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1753897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73080 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2630917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73084 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5262121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 438523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73090 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5262553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 877117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73096 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 584777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73098 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1754377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73102 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 877237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 438631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73108 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 584873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 438667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73114 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1316071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73116 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73120 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 15794137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73126 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2632573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73132 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2340257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73138 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 585113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 438847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73144 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73146 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1316647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73150 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2633437)⟩
end Erdos203Work.SmallBound
