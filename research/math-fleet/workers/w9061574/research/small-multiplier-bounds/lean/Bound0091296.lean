import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091296 (j : Fin 96) (h : (91296+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91296+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91296 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1643347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91302 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 365213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91306 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4382737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91308 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9861373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91314 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1095781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91320 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1643779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 547951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91326 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3287773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91330 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1643959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 365333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91336 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1644067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 365357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91344 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1096141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91348 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1096189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91350 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6577273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 548143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91360 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 730889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91362 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1461809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91366 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1644607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91368 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2192857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91374 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1462001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91378 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 731033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91380 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9869149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1096621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 548323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 548347)⟩
end Erdos203Work.SmallBound
