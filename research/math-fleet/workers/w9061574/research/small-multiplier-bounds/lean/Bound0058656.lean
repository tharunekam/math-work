import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0058656 (j : Fin 96) (h : (58656+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58656+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 58656 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58660 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7508609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58666 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1056007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 704029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58672 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3168343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58674 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 704101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58678 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4224889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58680 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 57037933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58684 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58690 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 469529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58692 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 939089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58696 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 45079297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58698 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6339493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58702 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1408873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 704461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 469673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 352267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58722 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58726 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1057087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 352399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 352411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58738 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2819473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58740 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 11278273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58744 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1057411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 234989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 117503)⟩
end Erdos203Work.SmallBound
