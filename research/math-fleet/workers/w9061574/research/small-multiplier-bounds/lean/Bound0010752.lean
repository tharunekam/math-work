import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0010752 (j : Fin 96) (h : (10752+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(10752+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 10752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10756 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 387253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10758 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 64579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 64591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 129229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 64627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10774 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 86201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 64663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 43133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10786 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 86297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 129469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10794 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 172721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10798 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10800 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 388837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10806 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 194527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 129733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 64879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10816 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 194707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10818 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 259657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10822 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 64951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10828 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 346529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10830 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 173297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 65011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10836 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 260089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10840 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 21683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10842 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 780697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10846 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 260329)⟩
end Erdos203Work.SmallBound
