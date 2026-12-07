import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024288 (j : Fin 96) (h : (24288+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24288+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 97157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24298 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1749529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24306 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 437527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 291829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 97301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24328 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 437923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24340 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 194729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 97373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24346 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 3116417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 97397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24352 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 584473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24354 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 438391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 292309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24360 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 438499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24364 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24370 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 779873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24376 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 585049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 292549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24382 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48767)⟩
end Erdos203Work.SmallBound
