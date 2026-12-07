import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0065664 (j : Fin 96) (h : (65664+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(65664+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 65664 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 787981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65668 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 525353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65670 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1050737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65674 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2364301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65676 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 394123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65688 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1182403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65692 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 788317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65694 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65698 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 525593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 788413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65704 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 525641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65706 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1051313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65710 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2102753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65716 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3548719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65722 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65728 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1183123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65730 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1051697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 394411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65740 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2103713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65742 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1051889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65746 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1183447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65748 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3550447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65754 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 14203081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131519)⟩
end Erdos203Work.SmallBound
