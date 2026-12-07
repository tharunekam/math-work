import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0094080 (j : Fin 96) (h : (94080+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(94080+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 94080 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10160749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 564523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94090 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1693639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 376373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94096 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2258329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94098 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 36134017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94102 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5081563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94104 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1505681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94108 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2258617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 564667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94114 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4517521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94116 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 376469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94120 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4517809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94122 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1129477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94126 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3388573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94128 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2259097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94132 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3388789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94134 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2259241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1694503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94140 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1129693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94144 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 376589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94150 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 564919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94156 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 753257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94158 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6779449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 564979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94164 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1506641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94168 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 753353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94170 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1130053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188351)⟩
end Erdos203Work.SmallBound
