import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0054336 (j : Fin 96) (h : (54336+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(54336+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 54336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 326023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54340 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2608369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54342 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 652117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 326083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54352 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54354 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54358 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 434873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54360 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 869777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54364 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 434921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 326203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 652453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54372 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3479873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54376 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1957573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54382 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1740257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 652621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54388 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 10442689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54390 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3916153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54394 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54396 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 11749753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54400 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54402 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 652837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 435257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54408 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 652909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54412 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54418 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 979543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54420 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2612209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54424 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 435401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 326563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54430 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108863)⟩
end Erdos203Work.SmallBound
