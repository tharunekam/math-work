import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0030336 (j : Fin 96) (h : (30336+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30336+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 30336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30346 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1092493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30348 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 546283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30352 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 5827777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30354 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30364 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1639711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30370 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1093357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30376 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1458097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30378 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1640467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30382 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1093789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 364621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30390 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 6564457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30394 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 243161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30396 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1094293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30400 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 243209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30402 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 486449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30412 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 729913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30418 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 973409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30420 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 29569213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30424 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 243401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30426 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 486833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182587)⟩
end Erdos203Work.SmallBound
