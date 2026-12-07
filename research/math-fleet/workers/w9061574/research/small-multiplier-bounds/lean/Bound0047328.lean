import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0047328 (j : Fin 96) (h : (47328+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(47328+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 47328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 567949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47332 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 567997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47334 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 852031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47338 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 378713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47340 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 757457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47344 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 378761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47346 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 189389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47350 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 378809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47352 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 568237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 852427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 189437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 284191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47368 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 378953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 284227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47374 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 852751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 189509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47380 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2274289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47382 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2558683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47386 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 379097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 568669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47392 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2559223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47394 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1137481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47398 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3412729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 284407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47406 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3034049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47412 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 189653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47416 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4552033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47418 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 853543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47422 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94847)⟩
end Erdos203Work.SmallBound
