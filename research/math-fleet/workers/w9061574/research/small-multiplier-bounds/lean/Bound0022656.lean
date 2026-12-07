import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0022656 (j : Fin 96) (h : (22656+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(22656+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 22656 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 543769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22660 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 407899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22662 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22666 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 544009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22668 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22672 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 725537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22674 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 362801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22678 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 408223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22680 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 362897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 136111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22690 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2450629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22692 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 272317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22696 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 817093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22698 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3677239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22702 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 726497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 408763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22710 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 272533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22714 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 181721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 136303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 136327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22722 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 363569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22726 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 545449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 136399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22734 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 363761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22738 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 181913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 136447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45503)⟩
end Erdos203Work.SmallBound
