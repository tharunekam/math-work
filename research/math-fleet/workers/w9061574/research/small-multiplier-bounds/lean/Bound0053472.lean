import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0053472 (j : Fin 96) (h : (53472+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(53472+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 53472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53476 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 962587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53478 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 641749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53490 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 855857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53494 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 962911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 213989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53502 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2889163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53506 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1284169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53508 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 963163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53512 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 642157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53518 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 963343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53520 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 642253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53524 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1284601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53532 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 214133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53536 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 428297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53538 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1284937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53542 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 642517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53544 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 856721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 642613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 964027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53562 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 857009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321403)⟩
end Erdos203Work.SmallBound
