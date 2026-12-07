import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0087552 (j : Fin 96) (h : (87552+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(87552+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 87552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87556 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8405473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87558 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 525379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 525391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87568 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1576243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1050853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87574 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1050901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87576 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1401233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87580 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2802593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1050997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87586 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 18918793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87588 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1051069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87592 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4730023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87594 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87598 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4730347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 525607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87606 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1051333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 700937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87618 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1577143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 525739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87624 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4731751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87628 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 701033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87630 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3154717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1051621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87640 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1577539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1051717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87646 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 701177)⟩
end Erdos203Work.SmallBound
