import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0032064 (j : Fin 96) (h : (32064+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(32064+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 32064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32068 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1539313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32070 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 513137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 384973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32086 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1540177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 385069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32092 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32098 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1540753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32100 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1540849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32106 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2054849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32112 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2055233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32116 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3083233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32122 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1156429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32124 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 385501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32128 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1028129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32130 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 385573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32140 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32148 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2057537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 385837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32158 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64319)⟩
end Erdos203Work.SmallBound
