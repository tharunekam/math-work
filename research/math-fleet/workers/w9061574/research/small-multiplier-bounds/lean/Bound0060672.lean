import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060672 (j : Fin 96) (h : (60672+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60672+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60672 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3883073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60676 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 485417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60678 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3276667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60684 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 970961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60690 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 728293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 364171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60696 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 242789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60700 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 242813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60706 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 485657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60708 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2914033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 728557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 364291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60718 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60720 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 11658433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60724 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 728701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60726 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1093087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60730 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1093159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60732 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2186389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 364423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 728869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 364471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60748 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 485993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60750 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 972017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60754 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 486041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 364543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60762 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13124809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60766 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1458409)⟩
end Erdos203Work.SmallBound
