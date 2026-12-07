import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009888 (j : Fin 96) (h : (9888+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9888+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 118669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 39581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9898 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 79193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9904 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 79241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9912 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 356869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9916 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 79337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9918 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 535627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9924 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 119101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9928 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 79433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 119173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9936 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 39749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9940 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 119293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9946 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 238729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 119389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9952 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 1910977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9954 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 39821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 119533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 39869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9970 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 79769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9972 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 119677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9978 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 179623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9982 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 119797)⟩
end Erdos203Work.SmallBound
