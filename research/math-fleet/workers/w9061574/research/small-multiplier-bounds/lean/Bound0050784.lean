import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050784 (j : Fin 96) (h : (50784+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50784+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50784 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 203141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50788 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 406313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50790 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 914239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 304771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50796 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1219129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50800 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50802 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 203213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50806 6) h)
  · exact ⟨4,4,(by norm_num1 : Nat.Prime 65845873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 609709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50814 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 609781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50818 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1219657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50820 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3659113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50824 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1829701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50826 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 203309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50830 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 609997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 305023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50838 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2745307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50842 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1830349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50844 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 203381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50848 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 915283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50850 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1830637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 305131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 203429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50860 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50862 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2746603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50866 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2441617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 610429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50874 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 610501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50878 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1221097)⟩
end Erdos203Work.SmallBound
