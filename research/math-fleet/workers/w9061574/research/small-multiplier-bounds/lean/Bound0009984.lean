import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009984 (j : Fin 96) (h : (9984+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9984+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9984 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 239641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9990 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 159857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9996 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 39989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10000 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 360037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10006 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 240169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10008 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 120157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 80153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10026 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 360973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10030 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10032 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 120397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10038 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 1626319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10048 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 180883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10050 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 160817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 60343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10066 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 80537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10068 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 40277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10074 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 161201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10078 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1088533)⟩
end Erdos203Work.SmallBound
