import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0061728 (j : Fin 96) (h : (61728+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61728+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 61728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 740749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 370399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61734 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 246941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 740893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 370483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61752 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3334663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61756 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2223253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61758 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2964433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61764 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1111771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 741229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 741253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 370663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 370687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61782 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3336283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 370723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 741469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 370759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 741541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1112383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61800 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2224837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61804 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 494441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61806 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 247229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61810 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1977953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 370879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61816 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1112707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61818 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 17803873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 741877)⟩
end Erdos203Work.SmallBound
