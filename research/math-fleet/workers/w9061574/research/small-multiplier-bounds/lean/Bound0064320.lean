import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064320 (j : Fin 96) (h : (64320+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64320+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 385927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64324 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1157851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64326 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2315773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64332 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 771997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64336 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2316133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64338 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4117697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64342 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4632697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 257381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64348 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 514793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64350 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1029617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 386131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 386143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64360 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 514889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64362 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4119233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64366 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1158607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64368 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1158643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64374 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 257501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64378 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1158823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 772573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64384 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1545241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64386 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9271729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64390 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2318077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64392 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1545433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 386383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 772789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64402 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3477763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 386431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64410 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 16489217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128831)⟩
end Erdos203Work.SmallBound
