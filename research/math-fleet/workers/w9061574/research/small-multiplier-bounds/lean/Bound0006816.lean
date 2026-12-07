import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0006816 (j : Fin 96) (h : (6816+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6816+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 6816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6826 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 54617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6828 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 737533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6832 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 163993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6846 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 369739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6850 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 246637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 82237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6862 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6864 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 109841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6868 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 219809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6876 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6886 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 881537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6888 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 1322689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6892 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 372223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6898 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 82813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6904 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 124291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 41467)⟩
end Erdos203Work.SmallBound
