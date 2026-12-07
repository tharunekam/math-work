import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0068544 (j : Fin 96) (h : (68544+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(68544+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 68544 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 822541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68548 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 548393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68550 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1096817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68554 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 548441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68556 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3290737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68560 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 548489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68566 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2468413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68568 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 274277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68572 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 274301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 822949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68580 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 822973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68584 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1234531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 274349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68592 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 823117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68598 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1646377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 823237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68604 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 823261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68608 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68614 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2195681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1235287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68628 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 274517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 823621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137279)⟩
end Erdos203Work.SmallBound
