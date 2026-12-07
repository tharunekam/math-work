import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0013728 (j : Fin 96) (h : (13728+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(13728+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 13728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13732 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 2966329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13734 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 164893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13752 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 165037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13756 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 660337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13758 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 330217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13764 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13770 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 247879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13776 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13780 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1322977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 165469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 165541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 165589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13800 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 662449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13806 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13810 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 441953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13812 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 497269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 82903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 165829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13822 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27647)⟩
end Erdos203Work.SmallBound
