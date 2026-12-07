import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0051072 (j : Fin 96) (h : (51072+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(51072+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 51072 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 612877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 306463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51078 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 919423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51082 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1634657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 306511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51088 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 408713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51090 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 817457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51096 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1839493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51102 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 8278687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 306643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 204437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 613357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 204461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51118 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 408953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 306727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 204509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51130 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 613573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51132 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 613597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 920467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51138 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 204557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51142 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1636577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 306871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 613813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51154 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 613861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51156 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 920827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51160 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 409289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51162 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 613957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51166 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 409337)⟩
end Erdos203Work.SmallBound
