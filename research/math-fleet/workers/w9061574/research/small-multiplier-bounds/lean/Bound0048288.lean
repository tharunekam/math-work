import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048288 (j : Fin 96) (h : (48288+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48288+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48288 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 869203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 193181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48298 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1545569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 579613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48304 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2608471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 289843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48310 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 386489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 579757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48316 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 386537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 579829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48322 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 579877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 193301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 579949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 289987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 193373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48348 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 870283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 290119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48354 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 773681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48358 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 9284929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48360 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 773777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48364 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 96731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 193469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48370 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 870679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 193493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48376 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 387017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 580549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48382 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3483577)⟩
end Erdos203Work.SmallBound
