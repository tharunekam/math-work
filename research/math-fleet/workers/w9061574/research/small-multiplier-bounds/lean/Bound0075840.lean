import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0075840 (j : Fin 96) (h : (75840+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(75840+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 75840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75844 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 910141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 303389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75852 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2730709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75856 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 606857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75858 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1820617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75862 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5462137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75864 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1213841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1820857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75874 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 607001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75880 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 607049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75882 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4097683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75886 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 607097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75888 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3642673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 303581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75898 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75910 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2429153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 455479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75916 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 607337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75918 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1366543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75924 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 911101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75928 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2429729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 911173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151871)⟩
end Erdos203Work.SmallBound
