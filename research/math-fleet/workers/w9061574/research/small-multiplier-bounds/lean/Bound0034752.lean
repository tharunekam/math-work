import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0034752 (j : Fin 96) (h : (34752+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(34752+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 34752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 208519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34756 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 625627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 625663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34762 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2502937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 208591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 208627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34774 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1669201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34776 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 139109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 208687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 139133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34786 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 4452737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34788 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1669873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 208759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 417541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34798 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 278393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 208807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34804 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 835321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 208843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34812 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5639707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34816 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 835609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34818 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2228417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34822 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5641327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34824 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 139301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34828 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 835897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34830 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 626959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34834 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1114721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34836 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1881199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34840 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 627139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34842 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 557489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34846 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 10035937)⟩
end Erdos203Work.SmallBound
