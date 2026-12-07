import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0090528 (j : Fin 96) (h : (90528+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(90528+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 90528 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 17381569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90532 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 34764673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90534 6) h)
  · exact ⟨6,3,(by norm_num1 : Nat.Prime 156444481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90538 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 724313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1086493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90544 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2173081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90546 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4346257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90556 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9780157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90558 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90564 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4890511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90568 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 724553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90574 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 724601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90576 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90580 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1630459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90582 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90586 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2174089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90592 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1087117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90594 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90598 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90606 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90610 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9785989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90618 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1631143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90622 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3262429)⟩
end Erdos203Work.SmallBound
