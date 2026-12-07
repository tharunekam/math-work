import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0097440 (j : Fin 96) (h : (97440+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(97440+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 97440 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1169293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97446 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1559153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 584707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 584719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97456 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 779657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97458 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4678033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97462 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3508669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 584791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97468 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2339257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97470 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3508957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97474 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3119201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 584863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97482 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7018777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 584923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 389957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2339833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 389981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97498 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 779993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97500 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7020073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 585031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 585043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97512 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2340313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97516 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3510613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97518 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97522 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 390101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97528 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 780233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97530 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1170373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97534 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 195071)⟩
end Erdos203Work.SmallBound
