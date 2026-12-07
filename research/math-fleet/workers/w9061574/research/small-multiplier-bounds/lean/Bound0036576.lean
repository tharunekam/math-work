import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036576 (j : Fin 96) (h : (36576+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36576+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36576 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36580 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1170593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36582 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1316989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36586 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36588 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1756273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36592 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5269393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36594 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36598 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 292793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36604 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 292841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36606 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1317853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36610 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1171553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36616 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1757617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36618 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 878953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36624 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 659251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36634 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 293081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36642 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2345153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36646 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 293177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36648 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2345537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36652 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 879673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36658 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 659863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36660 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 586577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36666 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36670 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1320157)⟩
end Erdos203Work.SmallBound
