import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014496 (j : Fin 96) (h : (14496+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14496+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14496 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 347929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14500 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 116009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14502 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 58013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14506 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 261127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14508 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 348217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 58061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14518 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 348457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14520 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 261379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14526 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 58109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14532 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 930113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14538 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 174469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14542 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1047097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14544 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 349081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14548 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 349177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 174613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14554 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 465761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 58229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14562 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 524269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 174829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14572 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 29147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14574 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 174901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14578 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 699793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14580 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 233297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 87547)⟩
end Erdos203Work.SmallBound
