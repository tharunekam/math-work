import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028800 (j : Fin 96) (h : (28800+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28800+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 172807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28804 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 921761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28806 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 460913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 172867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28812 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 345757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28816 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3112237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28818 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 518743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28822 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2075257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28824 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28828 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 691897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 172987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28834 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 519031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 173023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28840 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 230729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 173059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28846 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 519247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28848 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 519283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28852 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2769889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28854 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28860 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 519499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28864 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28866 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28870 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 230969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28872 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1039429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 173263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28878 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 693097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28882 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1039789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28884 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 519931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 346669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 173347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57791)⟩
end Erdos203Work.SmallBound
