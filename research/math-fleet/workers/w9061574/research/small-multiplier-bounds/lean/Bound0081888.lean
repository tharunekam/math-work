import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081888 (j : Fin 96) (h : (81888+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81888+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81888 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 327557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81892 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2620577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 327581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 982789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81900 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1310417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81906 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 327629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81910 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 655289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81912 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1965913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 491503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81918 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5898169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81924 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1310801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 983173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81936 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1310993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81942 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 983317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81946 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2950093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 327797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 491719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 491731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81958 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3934033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 983533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 983581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 327869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81970 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2623073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81972 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2951029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81976 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1475587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 327917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 491899)⟩
end Erdos203Work.SmallBound
