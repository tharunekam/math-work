import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0097248 (j : Fin 96) (h : (97248+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(97248+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 97248 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6223937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97254 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1750591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97258 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 18673729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97260 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1750699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97264 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 778121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 583603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97272 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1167277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97276 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 28015777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 389117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97282 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2334793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 389141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97288 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 778313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97290 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1556657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 389189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97300 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 778409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97302 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1167637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97306 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2335369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97308 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1167709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 583879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97314 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1557041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97318 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 778553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97320 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1167853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97324 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1751851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97326 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2335849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1167973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97332 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7007977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97336 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 778697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 389357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194687)⟩
end Erdos203Work.SmallBound
