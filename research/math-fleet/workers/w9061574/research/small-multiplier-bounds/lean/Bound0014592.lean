import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014592 (j : Fin 96) (h : (14592+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14592+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14598 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 262783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14602 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 175309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 175333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14616 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 350809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14626 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 117017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14628 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 263323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14632 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 2107153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14638 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 263503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14640 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 2811073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14644 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 263611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 263647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14650 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 58613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 175909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14664 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 58661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 176053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14674 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 352201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14676 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 234833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 58733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14686 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 117497)⟩
end Erdos203Work.SmallBound
