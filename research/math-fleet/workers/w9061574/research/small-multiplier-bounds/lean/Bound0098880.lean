import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098880 (j : Fin 96) (h : (98880+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98880+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98880 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1186573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98884 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 791081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 593323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1186693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98892 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 18987457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98896 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1780147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98908 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10682173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98910 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1582577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98916 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1582673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98920 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1780579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 593539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98926 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10684117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98928 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5342167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98932 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3165857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98934 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 395741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98938 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3166049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 593647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98946 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1781047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 593707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98952 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1583249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98956 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 791657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1187509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 197927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98964 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10688221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98968 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1187629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98970 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3562957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 593851)⟩
end Erdos203Work.SmallBound
