import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072960 (j : Fin 96) (h : (72960+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72960+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72960 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2626597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 291869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72970 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 583769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72972 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1751353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72976 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2627173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72978 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1313623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72984 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 875821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72988 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2335649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 437947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72996 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1167953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73000 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 876013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73002 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11826487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73006 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 584057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73008 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73012 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 28036993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 438091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 584153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73020 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1168337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73026 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3505297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73030 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 438223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73038 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 438259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 292181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 146099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73050 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 15779017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73054 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 876661)⟩
end Erdos203Work.SmallBound
