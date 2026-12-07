import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000384 (j : Fin 96) (h : (384+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(384+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 388 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 9337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 400 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 3209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 3257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 412 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 414 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 26561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 418 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 420 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 6737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 426 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 430 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 432 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 436 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 7867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 438 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 28097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 448 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 3593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 454 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 456 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 16453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 5557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 2803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 474 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 1901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 478 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 3833)⟩
end Erdos203Work.SmallBound
