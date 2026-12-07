import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0078144 (j : Fin 96) (h : (78144+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(78144+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 78144 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 937789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 937813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78154 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2500961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78156 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1406827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 468967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78162 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1250609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78166 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1876009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78174 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78178 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1407223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78180 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 15010753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78186 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2814733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78190 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 625529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78196 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1407547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78198 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3753553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 469219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78204 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4223071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78208 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 469267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78214 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2815741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 469303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78220 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7509217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78222 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 938677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 469363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78228 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1408123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78234 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78238 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 625913)⟩
end Erdos203Work.SmallBound
