import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100800 (j : Fin 96) (h : (100800+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100800+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100800 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10886509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100806 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1612913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100812 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100816 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3629413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100818 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 19357249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 604939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100824 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 403301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100828 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3226529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100830 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1209973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100834 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1210021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100840 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100842 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7260697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100846 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4840657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100848 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2420377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100852 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3630709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100854 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7261561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100858 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5446387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100864 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100866 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1613873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100872 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100876 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 807017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1210549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100884 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5447791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100888 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 807113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 605347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201791)⟩
end Erdos203Work.SmallBound
