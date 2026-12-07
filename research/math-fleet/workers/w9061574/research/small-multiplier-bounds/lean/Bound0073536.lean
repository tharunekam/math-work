import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0073536 (j : Fin 96) (h : (73536+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73536+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 73536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73542 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 882517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73546 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1765129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73548 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5295529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73554 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1176881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73558 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1765417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 882733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73564 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 588521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73570 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 588569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73572 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73576 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1324387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 441499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73584 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 441547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73594 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2649421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73596 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7948477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 441607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 441619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73606 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3974779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73608 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1766617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73612 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73618 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 588953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73620 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1325179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73624 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 441751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73626 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 294509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 73628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 73630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 147263)⟩
end Erdos203Work.SmallBound
