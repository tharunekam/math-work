import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052800 (j : Fin 96) (h : (52800+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52800+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52800 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 633613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52804 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1900981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52806 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52810 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 22814353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52818 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 950743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 633877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 316951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52828 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1267897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52830 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 950959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52836 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52840 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52842 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52846 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2536657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52848 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 951283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 634237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52854 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 634261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52858 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3805849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52860 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 845777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52864 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 951571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52866 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52872 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 211493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52878 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2855467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52884 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 846161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52888 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1269337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52890 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2538769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 317371)⟩
end Erdos203Work.SmallBound
