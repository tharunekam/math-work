import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0013824 (j : Fin 96) (h : (13824+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(13824+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 13824 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 165901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13828 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 331897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13830 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 995833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13834 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 110681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 83023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 83047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13842 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13846 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 110777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 166189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 166237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13854 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 498781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13858 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 249463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13860 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 249499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13864 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 110921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13866 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13872 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 749143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13876 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 333049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13878 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 333097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13888 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 166693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13902 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 333673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 83443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 166909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13918 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 250543)⟩
end Erdos203Work.SmallBound
