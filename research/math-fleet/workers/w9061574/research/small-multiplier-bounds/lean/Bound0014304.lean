import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014304 (j : Fin 96) (h : (14304+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14304+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14310 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 171733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14314 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14322 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 171877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14326 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 114617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14328 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 343897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 85999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14338 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 114713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14340 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 172093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14344 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 114761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14346 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14350 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14358 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 689233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14364 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 229841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14368 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 344857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14370 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 229937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 172597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14392 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 172717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14398 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 259183)⟩
end Erdos203Work.SmallBound
