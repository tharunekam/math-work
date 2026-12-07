import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096480 (j : Fin 96) (h : (96480+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96480+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1157773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96490 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3473677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96496 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5210839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96498 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 385997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96502 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1158037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96504 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2316121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96508 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 772073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96510 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1158133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96514 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96516 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5211919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 386093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96526 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 12355457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96528 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 386117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 579199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96534 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3475261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96538 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 772313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96540 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1737739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96544 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1158541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 579283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1158613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96552 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1544849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96556 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4634737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96558 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 386237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 579379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96564 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1545041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 579427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 579451)⟩
end Erdos203Work.SmallBound
