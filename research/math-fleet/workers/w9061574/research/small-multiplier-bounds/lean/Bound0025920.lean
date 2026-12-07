import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0025920 (j : Fin 96) (h : (25920+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(25920+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 25920 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 414737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25924 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 207401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25926 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 414833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 311173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25936 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 207497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25938 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1660097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25942 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 830177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25948 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25956 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1401679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 311533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 311557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25966 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 623209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25968 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1246513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25972 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 311677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25978 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 207833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 155887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 51971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25986 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1663169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25990 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 831713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25992 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 3742993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25996 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 623929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 103997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 156019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 104021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26008 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 208073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26010 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 468199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26014 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 208121)⟩
end Erdos203Work.SmallBound
