import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0099456 (j : Fin 96) (h : (99456+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(99456+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 99456 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99462 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99468 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1790443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99480 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1591697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99486 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4775377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99490 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4775569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99492 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99498 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1193989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99502 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5373163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 597031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99508 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7164649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99510 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4776529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99514 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 796121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99516 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1592273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 597127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99522 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3582829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99526 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 796217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99528 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 398117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99532 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3583189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99534 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1194421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99538 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5375107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1194493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 597271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99546 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1592753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199103)⟩
end Erdos203Work.SmallBound
