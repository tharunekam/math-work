import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004320 (j : Fin 96) (h : (4320+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4320+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4320 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 51853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 25951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4326 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 69233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 104089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 52069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4342 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 104233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4344 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 104281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 26107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4354 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 34841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 78427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4360 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 313993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4362 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 69809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 26203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 26251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4378 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 78823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4380 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 2129167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4384 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 35081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4386 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 157933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4390 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4392 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4396 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 79147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4402 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 26431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4410 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 79399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8831)⟩
end Erdos203Work.SmallBound
