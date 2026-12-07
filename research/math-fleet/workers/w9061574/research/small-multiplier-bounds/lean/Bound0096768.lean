import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096768 (j : Fin 96) (h : (96768+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96768+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 387077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96774 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1548401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96786 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1548593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96792 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 387173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96796 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 774377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 387197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96804 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1548881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96810 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3485197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96814 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 387269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96826 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9295393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96828 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1161949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96832 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1161997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 387341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96846 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1549553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96852 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6198593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 581143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 387437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96862 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193727)⟩
end Erdos203Work.SmallBound
