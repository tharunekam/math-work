import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0011616 (j : Fin 96) (h : (11616+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(11616+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 11616 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 185873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11620 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 209179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11628 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1674577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11632 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 139597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11634 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 186161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11644 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 139813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11652 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 139837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11656 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 93257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11658 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 279817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 69991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 140053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11676 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 210187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11680 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 560689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11688 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11692 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 140317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11694 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 280681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11698 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11704 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 280921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11706 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11710 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 140533)⟩
end Erdos203Work.SmallBound
