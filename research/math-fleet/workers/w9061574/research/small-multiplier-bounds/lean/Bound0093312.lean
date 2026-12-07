import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093312 (j : Fin 96) (h : (93312+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93312+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93312 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5038903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93316 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3359413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93318 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5039227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 373301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1119949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93330 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1679959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 373349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93342 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1493489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93348 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2240377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93352 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93354 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4481041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93358 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 746873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93360 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3360997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93366 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2240809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93370 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93376 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1680787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 373517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 560311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93388 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 747113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93390 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1494257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93394 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 747161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93396 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4483057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93400 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1681219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 373613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93406 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4483537)⟩
end Erdos203Work.SmallBound
