import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0022176 (j : Fin 96) (h : (22176+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(22176+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 22176 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 354833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 133087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22182 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1419713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22186 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 532489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 266269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22192 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 532633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22194 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 799021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22198 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 399583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22200 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 21579373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22204 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 399691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22206 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 399727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22210 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2398789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 88853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 133303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22218 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 533257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22222 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 266677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 133351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22228 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 400123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 133387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22234 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 266821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22236 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 800533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22240 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22242 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1423553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22246 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2135713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 88997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22258 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22260 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 267133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44543)⟩
end Erdos203Work.SmallBound
