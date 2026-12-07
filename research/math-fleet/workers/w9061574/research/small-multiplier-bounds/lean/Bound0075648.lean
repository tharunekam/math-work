import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0075648 (j : Fin 96) (h : (75648+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(75648+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 75648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 302597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75652 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1815673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 907909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75660 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2723797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 453991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75666 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2724013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75672 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 454039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 454063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75678 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1362223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75682 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 908197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 908221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75690 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1211057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 454183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75700 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 605609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 454219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75706 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2725453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75708 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 302837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75712 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2725669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75714 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 908581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75718 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3634513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75720 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 908653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 151451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 302909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75730 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 454387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 908797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75736 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1363267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75738 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1817737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75742 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1817833)⟩
end Erdos203Work.SmallBound
