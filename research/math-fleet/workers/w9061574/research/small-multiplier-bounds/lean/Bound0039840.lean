import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0039840 (j : Fin 96) (h : (39840+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39840+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 39840 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 717139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 159389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39850 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 318809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 239119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39856 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 717427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 159437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39862 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 239179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39864 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 637841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39868 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5103233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39870 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 478453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 239251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 239263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 239287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39882 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 957193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39886 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 319097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39888 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 957337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39892 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 957433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39894 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 478741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39898 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 718183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 478813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 159629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39912 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3831649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39916 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1437013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39918 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 479029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39924 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 159701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39928 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 319433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 239587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 239611)⟩
end Erdos203Work.SmallBound
