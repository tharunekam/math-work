import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0095040 (j : Fin 96) (h : (95040+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95040+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 95040 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1140493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95044 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4562161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 380189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95050 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9124897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1140637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95056 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 760457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1140709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95062 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 570379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 570391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95068 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 760553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95070 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1711279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95074 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1140901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95076 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 380309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 570487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95082 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 380333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95086 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2282089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95088 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6085697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95092 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3423349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95094 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2282281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95098 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3043169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95100 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1521617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95104 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 760841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 570643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 570667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95112 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 380453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95116 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 46226863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95118 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5136427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95122 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1141477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95124 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6088001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95128 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6849289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95130 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1141573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190271)⟩
end Erdos203Work.SmallBound
