import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0048672 (j : Fin 96) (h : (48672+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(48672+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 48672 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 778769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48676 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1168249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48678 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 194717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48684 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 876331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 292147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48694 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 389561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 292183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48700 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 876619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 194813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48706 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1168969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48708 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 584509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 584557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48714 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 194861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48718 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1169257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48720 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5261869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 292351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 292363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 194933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48736 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 389897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 584869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 292459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48744 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 194981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48750 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1755037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48754 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 97523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48762 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 195053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 48764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 48766 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 14044897)⟩
end Erdos203Work.SmallBound
