import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016416 (j : Fin 96) (h : (16416+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16416+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16416 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 886519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16422 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 197077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 98563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 65717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16432 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 394393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16434 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 197221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 197269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16440 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 197293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16444 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 131561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 65789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16450 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 592237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16452 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 592309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16456 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 394969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 65837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16462 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 98779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16464 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 592741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16470 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 263537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16474 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 296551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16476 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 296587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 98887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 98899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16486 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 296767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 65957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16492 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 65981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16498 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 198013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16504 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 792241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16506 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 66029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33023)⟩
end Erdos203Work.SmallBound
