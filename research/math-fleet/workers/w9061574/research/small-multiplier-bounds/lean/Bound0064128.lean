import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064128 (j : Fin 96) (h : (64128+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64128+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64132 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 769597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64138 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 12314689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64144 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 384919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64156 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 513257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64158 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1154863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64164 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64168 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64176 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1026833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64182 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9242353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64186 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2310733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64198 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64200 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1155619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64204 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64206 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1540969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64216 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1155907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 256877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64222 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4624057)⟩
end Erdos203Work.SmallBound
