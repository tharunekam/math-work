import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0047616 (j : Fin 96) (h : (47616+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(47616+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 47616 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 857107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47620 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 571453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47622 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 571477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 285763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47628 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3048257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47634 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 857431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47640 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 762257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 285871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47646 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1143529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47650 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 381209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 190613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47656 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 857827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47658 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1143817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47664 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2287921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 95339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 572053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47674 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 381401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 190709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47680 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 858259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47682 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1144393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47686 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1716733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 572269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47692 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 18314113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 286171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47698 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 24421889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47700 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1717237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 572461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47706 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 190829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47710 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 6107009)⟩
end Erdos203Work.SmallBound
