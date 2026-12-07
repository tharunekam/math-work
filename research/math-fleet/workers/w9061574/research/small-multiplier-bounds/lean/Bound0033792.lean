import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033792 (j : Fin 96) (h : (33792+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33792+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33792 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33796 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 608347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33804 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33810 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3245857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33816 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1826119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33820 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1082273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33822 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 811753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33826 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 608887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33828 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 405949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33832 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 202999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 203011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 406093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33844 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 270761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33850 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1624849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33852 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 812473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33856 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1218853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33858 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 406309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33862 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5485807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33864 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33868 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 270953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 203227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33876 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 813049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33882 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 203323)⟩
end Erdos203Work.SmallBound
