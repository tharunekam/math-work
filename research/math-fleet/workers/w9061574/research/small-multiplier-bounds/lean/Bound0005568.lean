import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0005568 (j : Fin 96) (h : (5568+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(5568+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 5568 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5572 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 66877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5574 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 133801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 33487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 33547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5592 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 402697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5596 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 44777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5598 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 33619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5604 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 67261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5608 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 403849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5610 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 100999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5614 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 909631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5616 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 33739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 101287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5628 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 101323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5632 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 135193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5634 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5640 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 541537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 33871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5646 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 90353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5650 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 101719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5656 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 203653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5658 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 67957)⟩
end Erdos203Work.SmallBound
