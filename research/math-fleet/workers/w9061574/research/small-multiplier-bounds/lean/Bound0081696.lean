import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081696 (j : Fin 96) (h : (81696+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81696+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 490183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81700 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81702 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4411963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81706 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1470727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81708 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3922033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 980557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81714 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1307441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81718 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1961257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81720 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2941957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81724 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 653801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81726 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1307633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 980773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81732 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1307729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81736 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 17655193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81738 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1961737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 163487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81744 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1471411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81748 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 653993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81750 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 23544289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81754 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 981061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 490543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81760 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 654089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 490579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81766 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1471807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81768 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4415527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81772 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 17662969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81774 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 981301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81778 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 654233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81780 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 981373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81784 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5888521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1472167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81790 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 981493)⟩
end Erdos203Work.SmallBound
