import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043296 (j : Fin 96) (h : (43296+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43296+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43300 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2078449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43302 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7015087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43306 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4157473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43308 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 779563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43314 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 693041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43318 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 346553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43320 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 693137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43324 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 346601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43326 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43330 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 346649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43332 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 519997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 260023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43342 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1386977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43344 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 780211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43348 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 346793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43350 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 520213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43356 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43360 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 780499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 260179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43366 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1561213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43368 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1040857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43372 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1561429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43374 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43378 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 347033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43380 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7027723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43386 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43390 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86783)⟩
end Erdos203Work.SmallBound
