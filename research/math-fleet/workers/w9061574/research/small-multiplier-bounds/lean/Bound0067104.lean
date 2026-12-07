import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067104 (j : Fin 96) (h : (67104+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67104+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67108 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67110 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 805333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67116 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1610809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67132 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 29001457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67134 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1611241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67138 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2148449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67144 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67146 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1611529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67150 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 8595329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67152 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67158 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67168 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1209079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67174 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 537401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 403063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67182 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67186 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 537497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 403159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67194 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67198 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134399)⟩
end Erdos203Work.SmallBound
