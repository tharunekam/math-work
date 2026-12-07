import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0011808 (j : Fin 96) (h : (11808+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(11808+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 11808 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11814 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 141829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11820 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 141853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11826 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11830 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11832 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11838 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 568273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11842 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11844 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11848 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 94793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11850 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 189617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11854 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 94841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11862 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 142357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11866 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 427213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 284857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11874 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11878 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 380129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11884 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 641791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11886 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 285289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11896 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 95177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 142789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 71419)⟩
end Erdos203Work.SmallBound
