import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0039072 (j : Fin 96) (h : (39072+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39072+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 39072 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 625169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39078 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1875793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39082 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39096 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1876657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39102 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 469237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39106 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 312857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 156437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39112 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 938713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39114 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 938761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 469429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39124 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 469501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39126 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 626033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39130 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1252193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39136 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1878577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39138 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6340519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39142 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 469717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39144 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4227661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39148 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2818729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39156 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 939769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 234979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 235003)⟩
end Erdos203Work.SmallBound
