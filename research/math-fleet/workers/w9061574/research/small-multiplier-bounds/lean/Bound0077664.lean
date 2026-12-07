import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0077664 (j : Fin 96) (h : (77664+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(77664+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 77664 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 931981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77668 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 621353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 466027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77674 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 932101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77676 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2796373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 466087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 310733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77686 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1398367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77688 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8390413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77692 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 310781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 932413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77704 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 621641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77706 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 310829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77710 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 932557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 466303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77718 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 25180957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 466339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 310901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77728 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 621833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77730 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2798317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77734 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1399231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 310949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77740 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2487713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77742 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 932917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 466483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77748 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 310997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77752 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16794649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77754 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 311021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77758 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 622073)⟩
end Erdos203Work.SmallBound
