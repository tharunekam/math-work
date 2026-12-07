import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0037536 (j : Fin 96) (h : (37536+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(37536+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 37536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 225223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37542 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 600689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37546 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 8110153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 150197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37552 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 901273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 150221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37558 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 7211329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37560 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 676099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37564 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 676171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37566 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2404289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 225427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37572 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2705257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37576 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 676387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 450949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37582 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37584 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2405441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37588 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 451069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 451093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37594 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 300761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 225583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37600 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 300809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 150413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37606 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 300857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 451309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37612 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37614 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 902761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 75239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37620 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 8126137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 225751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37626 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 602033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 37628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 37630 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3612577)⟩
end Erdos203Work.SmallBound
