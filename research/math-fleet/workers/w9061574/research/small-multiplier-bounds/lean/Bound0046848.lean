import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0046848 (j : Fin 96) (h : (46848+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46848+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 46848 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1124377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46852 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2530063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46866 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 187469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46872 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 562477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46876 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 375017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46878 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 843823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46882 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1125193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46884 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 562621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46888 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 375113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 562693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46894 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 844111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46896 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 750353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46900 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 375209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46906 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 375257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46908 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 187637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 187661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46918 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2252113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46930 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 375449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 563197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 281623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46938 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 844903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93887)⟩
end Erdos203Work.SmallBound
