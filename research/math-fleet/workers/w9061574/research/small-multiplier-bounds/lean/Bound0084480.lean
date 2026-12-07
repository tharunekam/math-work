import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084480 (j : Fin 96) (h : (84480+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84480+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84490 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 675929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84492 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84498 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1520983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84502 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84504 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1014061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84510 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1521199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84514 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4056721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 507103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84520 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3042757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 507139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 507163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84528 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12172177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84532 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 338141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1014493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84544 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2029081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84546 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1352753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84550 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 676409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 338213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84556 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2029369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84558 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 338237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84562 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2706017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84564 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6088681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84568 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4059313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84570 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1353137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169151)⟩
end Erdos203Work.SmallBound
