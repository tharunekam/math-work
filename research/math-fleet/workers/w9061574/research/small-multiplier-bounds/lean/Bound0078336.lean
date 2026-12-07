import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0078336 (j : Fin 96) (h : (78336+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(78336+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 78336 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4230199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78340 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78348 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 940189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78352 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78364 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 626921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78366 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 20061953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 940477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78384 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1254161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 940669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78394 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2508641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 940813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 940957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78418 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 627353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78420 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3764209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 470551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78426 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1254833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78430 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 627449)⟩
end Erdos203Work.SmallBound
