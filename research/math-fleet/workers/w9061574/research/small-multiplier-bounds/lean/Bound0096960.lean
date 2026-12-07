import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096960 (j : Fin 96) (h : (96960+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96960+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1163581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96966 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4654417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96972 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3491029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 387917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96982 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 31422493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96984 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1163821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96994 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1745911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97002 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3492109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97006 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 776057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97008 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2328217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97012 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97014 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1164181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97018 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1746343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97020 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1164253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97024 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 776201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97026 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97030 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 776249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 582223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97038 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5240107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 388181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1164589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97050 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 20963017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97054 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1746991)⟩
end Erdos203Work.SmallBound
