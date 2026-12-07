import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0082368 (j : Fin 96) (h : (82368+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82368+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 82368 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1976857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82372 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11861713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 988549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82386 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1318193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82390 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 988693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 329597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82402 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 988837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82404 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 988861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82408 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 988909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82410 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5933593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 164831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1483507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82420 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13352203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 329717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82432 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1978393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82434 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1978441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82438 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 659513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 329789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82450 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 659609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 494743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82458 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3958033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 989557)⟩
end Erdos203Work.SmallBound
