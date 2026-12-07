import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026784 (j : Fin 96) (h : (26784+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26784+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26788 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 321469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26790 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 428657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26796 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 482347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26802 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 643273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 214457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 321709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 160879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26814 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 4344031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26818 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26820 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 429137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26824 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 321901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26826 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26830 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1931833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26832 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 429329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26836 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 644089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26850 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 322213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26854 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 322261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26856 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 644569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 161167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 107453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26866 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1450819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 322429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26872 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 967429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26874 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 322501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 53759)⟩
end Erdos203Work.SmallBound
