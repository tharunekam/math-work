import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098592 (j : Fin 96) (h : (98592+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98592+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98596 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4732657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98598 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 37862017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98602 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98604 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1183261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98608 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 788873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1183333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98616 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2366809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98626 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 789017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98628 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4734193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98632 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1183597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98634 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3550861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 591847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98644 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1775611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98646 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1775647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1183813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98652 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1183837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98656 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 21309913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98658 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 394637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98662 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 31966813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98664 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1183981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98674 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3552301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98676 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1578833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 592087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 394733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98686 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5329099)⟩
end Erdos203Work.SmallBound
