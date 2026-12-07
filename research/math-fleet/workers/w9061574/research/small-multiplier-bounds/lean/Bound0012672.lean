import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012672 (j : Fin 96) (h : (12672+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12672+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12672 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12676 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 608497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12678 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 228223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 50741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12688 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 101513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12696 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 50789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12702 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 203249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12708 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 305017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12712 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 305113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12714 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 686611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12718 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12720 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 2060803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12724 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 305401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 50909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12732 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 305593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12738 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 50957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12742 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1223329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 152989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12754 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 229591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76603)⟩
end Erdos203Work.SmallBound
