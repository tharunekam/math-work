import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033312 (j : Fin 96) (h : (33312+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33312+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33316 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 799609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33318 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33322 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 799753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33324 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 799801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33328 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 266633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33330 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 533297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33334 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 266681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33340 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33342 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1200349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33346 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 600247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33348 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 600283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33352 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 400237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 200131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33358 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 600463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33360 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 533777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 200191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33366 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1601617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 200227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33376 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 267017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33378 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 600823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 400597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33384 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33388 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 801337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33390 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 601039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33394 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 200383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 200407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33402 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 400837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 200443)⟩
end Erdos203Work.SmallBound
