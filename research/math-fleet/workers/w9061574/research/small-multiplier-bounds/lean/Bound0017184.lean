import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0017184 (j : Fin 96) (h : (17184+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(17184+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 17184 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 206221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17188 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 309403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17190 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 4400897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17202 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 68813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17206 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 5575069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17208 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1101377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17212 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 413113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17220 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1239913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17224 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1860301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 68909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 413737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17248 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17250 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 207013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17254 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17256 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17262 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 276209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17266 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 932419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17268 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 414457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17272 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 414553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17274 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17278 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 414697)⟩
end Erdos203Work.SmallBound
