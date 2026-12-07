import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0032640 (j : Fin 96) (h : (32640+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(32640+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 32640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 391693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32644 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2350441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 130589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32652 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32656 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 587827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32658 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 587863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32662 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 195991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32668 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 261353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 392053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32676 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 784249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32682 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1176589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32686 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 784489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 392269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32698 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 261593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32700 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 588619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32704 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 261641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32706 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 130829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32710 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 392629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32722 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32724 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1178101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32728 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 589123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32730 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32734 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 261881)⟩
end Erdos203Work.SmallBound
