import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000672 (j : Fin 96) (h : (672+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(672+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 676 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 5417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 678 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 43457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 8269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 690 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 8293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 694 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 12511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 696 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 700 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 12619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 708 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 712 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 714 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 718 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 730 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 5849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 732 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 118747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 738 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 2957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 744 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 8941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 754 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 756 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 12113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 9157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4603)⟩
end Erdos203Work.SmallBound
