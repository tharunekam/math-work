import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0066720 (j : Fin 96) (h : (66720+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(66720+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 66720 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1067537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 800773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66736 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3603799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66738 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66742 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 25629313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 400471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66750 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6408097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66754 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 801061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66756 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1068113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66760 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1201699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 400579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66766 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 534137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66768 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1201843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66772 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 801277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 400651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66780 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1068497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 400723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 400759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66796 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1202347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66798 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3607147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66802 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2137697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66804 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 10822411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66808 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 534473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 801733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133631)⟩
end Erdos203Work.SmallBound
