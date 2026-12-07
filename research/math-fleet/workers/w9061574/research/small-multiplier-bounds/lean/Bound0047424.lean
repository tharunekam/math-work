import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0047424 (j : Fin 96) (h : (47424+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(47424+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 47424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 189701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47428 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 379433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 284587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47434 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1138441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 284623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47440 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4554337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 284659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47446 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 854047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47448 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 189797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 284731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47458 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 854263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 569533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47464 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 379721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 284803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47470 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 854479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 284839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47476 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 379817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47478 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2563867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 284899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47484 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2279281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47488 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 379913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47490 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 569893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47494 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4559521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 189989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47502 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7695487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47506 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1710253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47508 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 570109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 285091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47518 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2566027)⟩
end Erdos203Work.SmallBound
