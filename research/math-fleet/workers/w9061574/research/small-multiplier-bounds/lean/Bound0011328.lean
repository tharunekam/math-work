import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0011328 (j : Fin 96) (h : (11328+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(11328+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 11328 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11332 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 362657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11338 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11340 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 136093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11346 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11350 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 204319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 204427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 136309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11364 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 272761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11376 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 409573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 136573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11386 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 91097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11398 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 91193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 136813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 22811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11410 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 205399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11412 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 273913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 205507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11418 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 45677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 68539)⟩
end Erdos203Work.SmallBound
