import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0015072 (j : Fin 96) (h : (15072+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15072+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 15072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15076 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1628317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15088 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 120713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 181141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 271927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15108 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 2900929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15114 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 967361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15118 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 483809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15120 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 272179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15124 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 121001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15132 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 242129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 181669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 181717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15144 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 363481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 181789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 90931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15156 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 3880193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15162 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 181957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15166 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 728017)⟩
end Erdos203Work.SmallBound
