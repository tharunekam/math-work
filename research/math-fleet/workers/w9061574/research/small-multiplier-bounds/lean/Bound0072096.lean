import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072096 (j : Fin 96) (h : (72096+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72096+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72096 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 288389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 288413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1297927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72108 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1297963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 865357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 288461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72118 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3461713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 432727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72124 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2308001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72126 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1154033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72130 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2308193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 432799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72136 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 577097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72138 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5194009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 865717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72144 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 865741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 432907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72156 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1154513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72162 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 288653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 866029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72172 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2309537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72178 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1299223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72184 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 866221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 433123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72190 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144383)⟩
end Erdos203Work.SmallBound
