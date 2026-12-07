import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0099936 (j : Fin 96) (h : (99936+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(99936+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 99936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99940 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 799529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99942 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2398633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99946 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3598093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1199389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99954 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1199461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1199509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99960 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 48581047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 599803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99970 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3598957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99972 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1199677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99976 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 799817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99978 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2399497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 399941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99988 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1799803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1199893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99994 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 799961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99996 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 399989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100002 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6400193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1200109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100012 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3600469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 600091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100018 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1800343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100020 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1200253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100024 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1800451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100026 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 400109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100030 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200063)⟩
end Erdos203Work.SmallBound
