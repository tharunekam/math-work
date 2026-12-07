import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0049440 (j : Fin 96) (h : (49440+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49440+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 49440 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 593293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49444 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 890011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 296683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49450 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 890119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 296719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49456 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 395657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49464 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 890371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 296827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49474 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 890551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49476 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49482 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49486 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 395897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1187833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 296971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49498 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49500 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3564073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49504 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 396041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49506 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1188169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 297079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49516 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1188409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49518 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1188457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49522 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1188553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 297151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49528 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 891523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49530 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 891559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49534 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 594421)⟩
end Erdos203Work.SmallBound
