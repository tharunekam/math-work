import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072384 (j : Fin 96) (h : (72384+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72384+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 434311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 434347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72394 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 434407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72402 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2606509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72406 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1303327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 434479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72414 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2606941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72418 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 869053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72424 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2607301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 434563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72430 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 869173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72432 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72436 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 579497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72438 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1303903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72444 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3912031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 869413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72454 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 579641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 434743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72460 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1304299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72462 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 434803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72468 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3478513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 434839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72474 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1159601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72478 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10436977)⟩
end Erdos203Work.SmallBound
