import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076416 (j : Fin 96) (h : (76416+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76416+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76416 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16506073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76422 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1222769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76426 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 24762349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 458599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76434 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76438 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76440 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5503753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76444 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 611561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 458683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76450 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3669649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 458719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76456 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 611657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76458 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1835017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 917557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76464 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76470 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 19576577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76474 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 611801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 458863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 917773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76482 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76486 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1835689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 917869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 458959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 458971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76498 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 611993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 459007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 459031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76506 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76510 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2754397)⟩
end Erdos203Work.SmallBound
