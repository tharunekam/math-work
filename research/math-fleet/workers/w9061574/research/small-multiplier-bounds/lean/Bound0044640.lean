import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0044640 (j : Fin 96) (h : (44640+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(44640+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 44640 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 714257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44644 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 535741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44646 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1071529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44650 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44656 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 9645913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44658 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1071817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 535957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44664 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1607941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44668 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 357353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44670 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2144209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44674 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 536101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 268063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44682 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2859713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 268123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44688 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 268207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 536461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44706 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 715313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 268267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44716 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 357737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 178877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44722 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 536677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44724 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1610101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44728 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 89459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 536773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44734 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2147281)⟩
end Erdos203Work.SmallBound
