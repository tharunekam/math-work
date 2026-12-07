import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0089568 (j : Fin 96) (h : (89568+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89568+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 89568 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89572 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1074877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89578 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 716633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89580 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1074973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1075021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89598 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4300753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1075237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89604 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1433681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89608 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4838887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89610 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1433777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89614 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8603041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89626 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4302097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89628 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1613323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89632 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8604769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89634 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89638 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 717113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89644 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 717161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89650 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6454873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89656 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8607073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89658 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179327)⟩
end Erdos203Work.SmallBound
