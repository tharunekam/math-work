import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016320 (j : Fin 96) (h : (16320+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16320+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 97927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16324 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 391801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16326 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 65309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 97987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16332 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 195997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16336 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 294067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 65357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 65381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16348 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 523169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16350 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 294319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16354 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 130841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 98143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16360 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 294499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 98179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16366 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 392809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 196429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 196477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 98251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 196549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16380 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 294859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 98323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16390 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16392 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 196717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16396 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 787057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16398 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 393577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 98419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16404 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 295291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16408 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 295363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 98467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32831)⟩
end Erdos203Work.SmallBound
