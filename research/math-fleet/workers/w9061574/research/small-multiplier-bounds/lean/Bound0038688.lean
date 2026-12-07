import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038688 (j : Fin 96) (h : (38688+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38688+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38688 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 696403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38692 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1238177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38698 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1857553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38704 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 696691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38706 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 619313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38710 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3716257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 464557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 154877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38722 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38724 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2091151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 464749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 464773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38736 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 619793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38740 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 309929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38746 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 309977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38748 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 929977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38752 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 930073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38754 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 465061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38758 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2790649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 155069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38772 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 465277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38778 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2094067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 232699)⟩
end Erdos203Work.SmallBound
