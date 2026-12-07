import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079680 (j : Fin 96) (h : (79680+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79680+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 318749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79690 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 637529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79692 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1912633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79696 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3825457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79698 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5100737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79704 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1434691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79708 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1913017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79710 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5739193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79716 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2869813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79720 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5739913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79726 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 637817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 318917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79738 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5741209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79740 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1435339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79752 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 957037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79756 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1435627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79758 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79764 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 319061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 159539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 478651)⟩
end Erdos203Work.SmallBound
