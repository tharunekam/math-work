import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0082080 (j : Fin 96) (h : (82080+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82080+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 82080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 492487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 492511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 492523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82090 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82096 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1477747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82098 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 492619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82104 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82108 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3941233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82110 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1477999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82116 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1970809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82120 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1478179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82122 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 15767617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 492763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82128 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5913289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82132 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82134 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1314161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82138 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82140 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3942769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82144 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82150 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2628833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82152 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5257793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82156 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 657257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82158 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 328637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 492979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 985981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82168 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2629409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 493027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82174 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 986101)⟩
end Erdos203Work.SmallBound
