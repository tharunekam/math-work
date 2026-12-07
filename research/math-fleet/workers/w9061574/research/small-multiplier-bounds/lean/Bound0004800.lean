import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004800 (j : Fin 96) (h : (4800+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4800+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4804 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 86491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 28879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4816 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 1560709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 57829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4822 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 173629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4824 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4828 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 86923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4830 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 57973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4834 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 116041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4840 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 38729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4842 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4846 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 116329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 58189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 58237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4854 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4866 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4872 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 58477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4876 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 175573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 58549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 19541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4888 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 39113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 29347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9791)⟩
end Erdos203Work.SmallBound
