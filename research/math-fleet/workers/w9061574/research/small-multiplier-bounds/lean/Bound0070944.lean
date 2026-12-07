import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0070944 (j : Fin 96) (h : (70944+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70944+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 70944 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1277011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70948 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1277083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 851413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70954 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3405841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70956 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1702969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70960 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 567689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70962 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 425779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70966 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 567737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70968 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7664653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70972 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 425839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 425851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70978 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70980 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2555317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70984 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 141971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70986 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 283949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70990 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9086849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 425959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70996 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2555893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70998 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4543937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71002 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71004 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1136081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71010 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2556397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 426103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71020 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 852253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71022 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 426163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 426211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71038 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 30688849)⟩
end Erdos203Work.SmallBound
