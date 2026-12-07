import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0039936 (j : Fin 96) (h : (39936+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39936+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 39936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 239623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39940 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1278113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39942 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 159773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39946 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 319577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39948 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 958777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39952 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 239731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39958 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 319673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 479533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 479581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 159869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39972 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 8634169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39976 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 319817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39978 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 479749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39984 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 479821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 239947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39994 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 719911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39996 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 719947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 240007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40002 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 640049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 240043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40008 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 960217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 480157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40014 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5762161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40020 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2881513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40026 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 960649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 480373)⟩
end Erdos203Work.SmallBound
