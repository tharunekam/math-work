import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0015936 (j : Fin 96) (h : (15936+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15936+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 15936 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 254993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15942 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 63773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15946 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 287047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15948 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 382777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15952 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 191509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 191533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15970 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 766609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15972 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 191677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15976 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 127817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15978 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 191749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15982 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 511457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15988 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 127913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 95947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 31991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15996 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 575893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 96043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16008 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16012 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16014 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 864811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 128153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16020 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 256337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16026 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 64109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16030 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 32063)⟩
end Erdos203Work.SmallBound
