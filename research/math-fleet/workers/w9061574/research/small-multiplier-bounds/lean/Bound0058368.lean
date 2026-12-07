import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0058368 (j : Fin 96) (h : (58368+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58368+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 58368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58374 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 934001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58378 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2802193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 700573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58384 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 467081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58386 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 350347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58392 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 700717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58396 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1051147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 700789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58402 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 700837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 700933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58414 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1051471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58420 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2804209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58422 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 350563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58428 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4206889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58434 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 701221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58438 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1051903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58440 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2805169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58444 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 701341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58446 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2805457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 350719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58456 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 467657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116927)⟩
end Erdos203Work.SmallBound
