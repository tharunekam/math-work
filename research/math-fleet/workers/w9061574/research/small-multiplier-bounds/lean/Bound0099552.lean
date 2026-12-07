import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0099552 (j : Fin 96) (h : (99552+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(99552+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 99552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1792027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99558 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4778833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99562 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1194757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99568 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 796553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99570 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1792279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99576 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1792387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99580 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3186593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1194997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 597523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 597559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99594 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1195141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1195189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99600 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 19123393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 597643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99610 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 796889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 597679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 796937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99618 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99622 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99624 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1195501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99628 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 797033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99630 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1195573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99634 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7173721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1195693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 597859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1793647)⟩
end Erdos203Work.SmallBound
