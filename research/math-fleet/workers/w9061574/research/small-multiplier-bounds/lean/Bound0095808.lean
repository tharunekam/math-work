import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0095808 (j : Fin 96) (h : (95808+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95808+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 95808 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6898249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 383261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95818 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 766553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95820 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1533137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95824 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1149901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 574963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95830 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 12266369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95832 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3449989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95836 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4600177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95838 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6900409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95842 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1150117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95844 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1150141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95850 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1150213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 575131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 383429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95860 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1725499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95862 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1533809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 575203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95868 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 18406849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 575251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95878 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2301097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95880 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1725859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95884 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1725931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 383549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95892 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 383573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95896 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1726147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95898 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4603153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95902 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1150837)⟩
end Erdos203Work.SmallBound
