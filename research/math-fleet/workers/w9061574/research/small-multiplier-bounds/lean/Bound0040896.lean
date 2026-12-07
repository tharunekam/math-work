import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040896 (j : Fin 96) (h : (40896+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40896+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 245383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40900 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 245407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40902 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40906 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 981769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40908 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40912 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 490957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40914 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 245527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40924 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 327401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 245563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 245587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40936 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 736867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40938 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 736903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40942 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 982633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40948 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40950 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 737119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40954 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 491461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40956 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1965937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40960 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 327689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40966 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 327737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40968 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2622017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40972 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 491677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40978 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5245313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40980 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 491773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 737767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40990 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4427029)⟩
end Erdos203Work.SmallBound
