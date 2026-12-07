import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0017760 (j : Fin 96) (h : (17760+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(17760+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 17760 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 213133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17772 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 284369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 213349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17784 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 284561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17788 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 569249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17800 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17802 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 213637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17806 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 427369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17808 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17812 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 427513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17818 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 142553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17820 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1924669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17824 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 142601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 106963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17830 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 213973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17832 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17836 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 142697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 214069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17842 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1712929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 214189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17850 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 214213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17854 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 142841)⟩
end Erdos203Work.SmallBound
