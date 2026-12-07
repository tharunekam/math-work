import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0042816 (j : Fin 96) (h : (42816+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(42816+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 42816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 171293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42826 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1541773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 171317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 171341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42838 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5483393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 514093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42846 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1028329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42852 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 685649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42856 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 771427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42858 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 514309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42862 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 514357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42864 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1028761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 514429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42870 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 514453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 257263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 257287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42882 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2315683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42886 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1029289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 514669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42892 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1029433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 257371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42898 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 343193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 257407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42904 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1372961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 171629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42910 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 343289)⟩
end Erdos203Work.SmallBound
