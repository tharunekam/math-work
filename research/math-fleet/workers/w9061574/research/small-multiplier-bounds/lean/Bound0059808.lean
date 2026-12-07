import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0059808 (j : Fin 96) (h : (59808+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(59808+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 59808 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 239237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59814 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 957041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59818 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1435657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59820 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2871409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59826 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2153773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 358987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59832 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 239333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59836 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 478697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 239357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59844 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4308841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59850 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4309273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59854 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2873041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 239429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59860 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59862 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 718357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59866 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 478937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59868 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3232927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59874 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1077751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59880 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1077859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59884 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 359323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 119783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 718717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59896 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5750113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 239597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 359419)⟩
end Erdos203Work.SmallBound
