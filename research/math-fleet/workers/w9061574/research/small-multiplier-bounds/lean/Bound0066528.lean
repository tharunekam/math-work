import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0066528 (j : Fin 96) (h : (66528+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(66528+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 66528 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66532 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 798397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66534 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1197631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66538 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 532313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66540 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1197739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66552 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4791817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66556 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1597369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66558 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1198063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66568 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1597657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66570 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1065137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66574 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 532601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66576 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7190317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66580 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2396917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66582 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66588 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1598137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66592 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66594 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66598 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4795129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66600 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1198819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66604 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1598521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66612 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1065809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66616 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 8526977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66618 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399739)⟩
end Erdos203Work.SmallBound
