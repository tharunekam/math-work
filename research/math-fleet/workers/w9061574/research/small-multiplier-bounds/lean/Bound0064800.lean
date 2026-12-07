import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064800 (j : Fin 96) (h : (64800+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64800+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64800 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4665673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64804 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 777661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64806 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 259229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64810 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2333197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 259277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 777877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64824 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 777901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64828 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2074529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64830 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1037297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64842 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1037489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 259397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64854 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 259421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64864 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1167571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64866 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1037873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64872 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4670857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64876 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 18684577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64878 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 259517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 389299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64884 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6228961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64888 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1557337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 778693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64894 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 519161)⟩
end Erdos203Work.SmallBound
