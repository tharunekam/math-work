import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036864 (j : Fin 96) (h : (36864+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36864+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36864 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 663571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36868 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 294953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 221227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36876 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 590033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36880 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 295049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36882 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 590129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 663967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36888 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 147557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36892 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1180577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36894 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 590321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 442789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36900 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5977963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36904 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 442861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 147629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36912 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 590609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36916 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 664507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36918 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1993627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36924 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1772401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 221587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36934 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 443221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 221623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36942 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 147773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36946 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 665047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 443389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36952 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36954 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1773841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36958 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 887017)⟩
end Erdos203Work.SmallBound
