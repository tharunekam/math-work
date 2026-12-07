import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000864 (j : Fin 96) (h : (864+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(864+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 864 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 10429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 874 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 7001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 876 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 14033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 880 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 15859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 882 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 888 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 898 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 7193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 924 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 928 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 7433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 11173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 952 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 954 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 958 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 7673)⟩
end Erdos203Work.SmallBound
