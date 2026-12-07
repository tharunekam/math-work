import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012096 (j : Fin 96) (h : (12096+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12096+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12096 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 217747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12114 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 145381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12130 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 436717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12138 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 291337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12148 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 583153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 72931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12156 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 437653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 145933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12162 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 194609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12166 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 1557377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12168 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 48677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 73039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12174 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 438301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12178 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12180 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 146173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12186 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 292489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12190 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 390113)⟩
end Erdos203Work.SmallBound
