import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0083328 (j : Fin 96) (h : (83328+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(83328+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 83328 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5333057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83338 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83340 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1333457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83344 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2000281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 500083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83350 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 500119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83356 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 666857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83358 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1500463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 500179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83364 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1000381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1000453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83374 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3001501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83376 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1500787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 500287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83386 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4002577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1000669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83392 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2668577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 333581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83400 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9007309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 500431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 500443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83412 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5338433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83416 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2002009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83418 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4504627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83422 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 166847)⟩
end Erdos203Work.SmallBound
