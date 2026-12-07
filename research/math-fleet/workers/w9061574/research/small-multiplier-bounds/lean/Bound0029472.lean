import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0029472 (j : Fin 96) (h : (29472+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(29472+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 29472 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 353677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29476 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2829793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29478 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29482 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29484 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 530731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29490 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1061677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29494 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29508 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29512 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 944417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29518 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 236153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29526 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1594459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29532 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1063189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29538 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 354469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29542 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 945377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29544 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 472721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29548 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1418353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29550 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 472817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 354661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 532027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29562 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29566 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 709609)⟩
end Erdos203Work.SmallBound
