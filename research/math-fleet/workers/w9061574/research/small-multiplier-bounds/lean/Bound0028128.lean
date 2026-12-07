import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028128 (j : Fin 96) (h : (28128+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28128+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28128 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 675097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28132 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28134 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 450161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28138 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 337669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28140 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 450257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28144 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 225161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 112589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28150 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1351249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 337837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 168943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 675817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28162 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 337957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 168991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28168 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 225353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 507079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28174 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 507151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 169063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28180 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2029033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28182 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 338197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28186 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1352977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 112757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 169159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 338341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 338389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28200 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 338413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28204 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 338461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 169243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28210 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 225689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28212 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 677113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28216 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 507907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 112877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 169339)⟩
end Erdos203Work.SmallBound
