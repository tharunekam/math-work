import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072864 (j : Fin 96) (h : (72864+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72864+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 437191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72868 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1311643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72870 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1165937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72874 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1749001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72876 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 291509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 437287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72882 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 874597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1311967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72888 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1749337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72892 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3936223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72894 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4665281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72898 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 874813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72904 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2624581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72906 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2624653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72912 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 874957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72916 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 583337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 291677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 437539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72924 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 291701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72928 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1750297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 437587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72934 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 583481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72936 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1312867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72940 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7002337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72942 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 875317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72946 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 583577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 875389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 437719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72954 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5252761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72958 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 583673)⟩
end Erdos203Work.SmallBound
