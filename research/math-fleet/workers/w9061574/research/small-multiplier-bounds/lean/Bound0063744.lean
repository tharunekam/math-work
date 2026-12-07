import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0063744 (j : Fin 96) (h : (63744+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(63744+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 63744 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6119521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 764989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 382507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63754 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1147591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63756 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1020113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 382567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63762 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 255053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63766 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 510137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 255077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63772 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1530553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63774 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1020401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63778 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 510233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63780 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2296117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63784 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3444391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 255149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63792 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 255173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63796 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1531129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 255197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63804 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1020881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63808 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3062833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 382867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63814 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 765781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63816 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1021073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 382939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63826 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 510617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63828 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 765949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63832 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 382999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 383011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 127679)⟩
end Erdos203Work.SmallBound
