import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062496 (j : Fin 96) (h : (62496+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62496+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 249989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62502 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 250013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62508 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 250037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62512 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 750157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62518 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 500153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62524 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2250901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62526 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 250109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62532 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3376783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62538 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1500937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62544 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1000721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62548 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 500393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 750613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 750661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62556 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1501369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62562 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 250253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62566 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3378619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 750829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62572 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2002337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 250301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62578 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1501897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62580 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1126459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 375523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125183)⟩
end Erdos203Work.SmallBound
