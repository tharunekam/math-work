import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0029568 (j : Fin 96) (h : (29568+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(29568+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 29568 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29572 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 354877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29574 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 473201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29586 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 710089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29596 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1598239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29598 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 532783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29602 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29604 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 355261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29608 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29610 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 532999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29616 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1599319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 59243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29622 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 355549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29632 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1066789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 355669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29640 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3201229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29644 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 237161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 118589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29652 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1067509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 355909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29662 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 177979)⟩
end Erdos203Work.SmallBound
